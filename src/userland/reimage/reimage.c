/* SPDX-License-Identifier: BSD-2-Clause
 * SPDX-FileCopyrightText: Copyright (c) 2026 flux and the FGX contributors
 *
 * FGX-Provenance: none.  Original FGX code.
 *
 * reimage -- replace the disk the system is running from with an image
 * fetched by HTTP.  See reimage(8).
 *
 *     reimage host port       check the image, leave the request, reboot
 *     reimage -r              /etc/rc: carry the request out
 *     reimage -u host port    put in place the files that changed
 *     reimage -d disk host port   write the image on a disk that is not in use
 *     reimage -b host port    the same on another partition of the SD card,
 *                             and start the machine from that
 *
 * tools/reimage.py is the server, and describes what it sends: the blocks of
 * the image that hold something, in runs.
 *
 * The writing is done from /etc/rc because that is the one time it can be:
 * the network is up, the security level is still 0 so the mounted root's raw
 * device may be written, and no daemon has started that would write a file
 * to the old file system.
 *
 * FROM THE FIRST WRITE ON, NOTHING MAY BE READ FROM A FILE, and the file
 * system must not be synced: the kernel still believes in the old one.  So
 * every name is resolved and every descriptor opened before that, a failure
 * is retried rather than reported by exiting, and the end is reboot(2) with
 * RB_NOSYNC from this process.
 *
 * -d has none of that either: the disk must not be mounted.
 *
 * -b is -d and what else a new system beside the running one takes: the
 * partition, a look at the file system, this machine's settings, the mark in
 * the partition table that the boot program goes by, and the restart.  The mark
 * is last.  Whatever stops it before that, the machine starts as it did.
 *
 * -u has none of that: it is an ordinary program on an ordinary file system.
 * It sends /etc/manifest and does what comes back, a line at a time; the lines
 * are described in tools/reimage.py.  Each file is written beside the one it
 * replaces, and the renames start when the last of them is there.
 */
#include <sys/param.h>
#include <sys/types.h>
#include <sys/dir.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define REQUEST "/etc/reimage"
#define MANIFEST "/etc/manifest"
#define DISK    "/dev/rsd0"
#define ROOT    "/dev/sd0"      /* DISK, as the mount table names it */
#define BLK     1024            /* the image is counted in these */
#define RUN     16              /* most blocks in a run */
#define SUPER   1L              /* the superblock's */
#define MAGIC   "FGXIMG1\n"
#define STALL   60              /* seconds of silence before a new connection */

#define CARD    "/dev/mmc0"     /* the SD card; its partitions are a to d of it */
#define HERE    "/tmp/reimage.d"        /* where -b looks into a partition */
#define TABLE   446             /* fdisk(8): in the first sector, 16 bytes each */
#define FGX     0x9F
#define ALIGN   8192L           /* sectors, 4 MB */
#define ROOM    131072L         /* and 64 MB, all that the boot program reads */
#define ENTRY(n)        (&sec[TABLE + 16 * (n)])
#define START(e)        (*(long *)&(e)[8])
#define SIZE(e)         (*(long *)&(e)[12])

int mkdir(), utimes(), system();
static void fail();

static char *buf, *chk;
static char req[512];
static char host[128], port[8];
static struct sockaddr_in sa;
static int disk, sock, mani = -1;
static char *target = DISK;
static int beside;              /* -b */
static int inside;              /* -b has target mounted */
static char whose[64];          /* the system that look() saw */
static unsigned char sec[BLK];  /* the SD card's first block */
static char part[] = "/dev/mmc0?";
static char in[2048];           /* read from sock and not used yet */
static int inpos, inlen;
static long pos;                /* bytes of the body used so far */

struct head {
    char magic[8];
    long send;                  /* blocks that follow */
    long size;                  /* blocks in the volume */
};

struct run {
    long first, count;
};

static int
resolve()
{
    struct hostent *he;

    memset((char *)&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_port = htons((unsigned short)atol(port));
    sa.sin_addr.s_addr = inet_addr(host);
    if (sa.sin_addr.s_addr != (unsigned long)-1)
        return (0);
    he = gethostbyname(host);
    if (he == NULL || he->h_addrtype != AF_INET) {
        fprintf(stderr, "reimage: unknown host %s\n", host);
        return (-1);
    }
    memcpy((char *)&sa.sin_addr, he->h_addr, sizeof sa.sin_addr);
    return (0);
}

/* Exactly n bytes from the connection into p, or -1. */
static int
fill(s, p, n)
    int s, n;
    char *p;
{
    fd_set r;
    struct timeval tv;
    int k;

    while (n > 0) {
        if (inpos < inlen) {
            k = inlen - inpos < n ? inlen - inpos : n;
            memcpy(p, &in[inpos], k);
            inpos += k;
            p += k;
            n -= k;
            continue;
        }
        FD_ZERO(&r);
        FD_SET(s, &r);
        tv.tv_sec = STALL;
        tv.tv_usec = 0;
        k = select(s + 1, &r, (fd_set *)0, (fd_set *)0, &tv);
        if (k < 0 && errno == EINTR)
            continue;
        if (k <= 0)
            return (-1);
        if (n >= sizeof in) {
            k = read(s, p, n);
            if (k > 0) {
                p += k;
                n -= k;
            }
        } else {
            k = read(s, in, sizeof in);
            inpos = 0;
            inlen = k > 0 ? k : 0;
        }
        if (k < 0 && errno == EINTR)
            continue;
        if (k <= 0)
            return (-1);
    }
    return (0);
}

/* Ask for the image.  Returns 0 with sock at the first byte of the body, or -1
 * having said why. */
static int
fetch()
{
    static char line[256];
    int n, first;

    inpos = inlen = 0;
    sock = socket(AF_INET, SOCK_STREAM, 0);
    if (sock < 0 || connect(sock, (struct sockaddr *)&sa, sizeof sa) < 0) {
        fprintf(stderr, "reimage: cannot connect to %s port %s (error %d)\n",
            host, port, errno);
        goto bad;
    }
    n = strlen(req);
    if (write(sock, req, n) != n)
        goto lost;
    if (mani >= 0) {
        lseek(mani, 0L, 0);
        while ((n = read(mani, chk, RUN * BLK)) > 0)
            if (write(sock, chk, n) != n)
                goto lost;
    }
    for (first = 1;; first = 0) {
        for (n = 0;;) {
            if (fill(sock, &line[n], 1) < 0)
                goto lost;
            if (line[n] == '\n')
                break;
            if (n < sizeof line - 2)
                n++;
        }
        if (n > 0 && line[n - 1] == '\r')
            n--;
        line[n] = '\0';
        if (first) {
            if (strncmp(line, "HTTP/1.", 7) != 0 ||
                strncmp(line + 8, " 200", 4) != 0) {
                fprintf(stderr, "reimage: the server says: %s\n", line);
                goto bad;
            }
        } else if (n == 0)
            return (0);
    }
lost:
    fprintf(stderr, "reimage: lost the connection\n");
bad:
    if (sock >= 0)
        close(sock);
    return (-1);
}

/* Is this an image? */
static int
image(h)
    struct head *h;
{
    memset((char *)h, 0, sizeof *h);
    if (fill(sock, (char *)h, sizeof *h) < 0 ||
        strncmp(h->magic, MAGIC, 8) != 0 || h->size < 1024 ||
        h->send < 1 || h->send > h->size) {
        fprintf(stderr, "reimage: that is not tools/reimage.py's answer\n");
        return (0);
    }
    return (1);
}

/* Is this something to put on the disk?  Its last sector must be there. */
static int
sane(h)
    struct head *h;
{
    if (!image(h))
        return (0);
    if (lseek(disk, h->size * BLK - 512, 0) < 0 || read(disk, chk, 512) != 512) {
        fprintf(stderr, "reimage: %ld KB will not fit on %s\n", h->size, target);
        return (0);
    }
    return (1);
}

/* The next n bytes of the body, however many connections that takes: a new one
 * starts from the first byte, and what was used already is read past. */
static void
get(p, n)
    char *p;
    int n;
{
    long skip;
    int k;

    while (fill(sock, p, n) < 0) {
        close(sock);
        for (;;) {
            printf("\nreimage: connecting again\n");
            sleep(5);
            if (fetch() < 0)
                continue;
            for (skip = pos; skip > 0; skip -= k) {
                k = skip > BLK ? BLK : (int)skip;
                if (fill(sock, chk, k) < 0)
                    break;
            }
            if (skip == 0)
                break;
            close(sock);
        }
    }
    pos += n;
}

/* n bytes of buf onto the disk.  What is there is read first and left alone
 * when it is the same already; what is written is read back by the next time
 * round. */
static int
put(at, n)
    long at;
    unsigned n;
{
    int try;

    for (try = 0; try < 6; try++) {
        if (lseek(disk, at, 0) == at && read(disk, chk, n) == n &&
            memcmp(buf, chk, n) == 0)
            return (0);
        if (try > 0)
            printf("\nreimage: bad write at %ld (error %d), trying again\n",
                at, errno);
        if (lseek(disk, at, 0) == at)
            write(disk, buf, n);
    }
    return (-1);
}

/* The image onto target.  Returns -1 if nothing was written, and 0 when all of
 * it was, which with DISK it does not live to do.
 *
 * On another disk the superblock goes last.  Half an image is no file system
 * then, for /etc/rc, which tries every partition for the shows', or for -b. */
static int
carryout()
{
    static char super[BLK];
    struct head h;
    struct run r;
    long done, said;

    if (fetch() < 0)
        return (-1);
    if (!sane(&h)) {
        close(sock);
        return (-1);
    }
    pos = sizeof h;
    printf("reimage: writing %ld KB to %s%s\n", h.send, target,
        target == DISK ? "; do not turn the power off" : "");
    fflush(stdout);
    signal(SIGINT, SIG_IGN);
    signal(SIGQUIT, SIG_IGN);
    signal(SIGTSTP, SIG_IGN);
    signal(SIGHUP, SIG_IGN);
    signal(SIGTERM, SIG_IGN);
    signal(SIGPIPE, SIG_IGN);
    sync();

    for (done = said = 0;; done += r.count) {
        if (done - said >= 512 || done == h.send) {
            printf("\r%ld of %ld KB", done, h.send);
            fflush(stdout);
            said = done;
        }
        get((char *)&r, sizeof r);
        if (r.count == 0)
            break;
        if (r.count < 0 || r.count > RUN || r.first < 0 ||
            r.first + r.count > h.size) {
            printf("\nreimage: the server sent nonsense; stopped\n");
            goto stop;
        }
        get(buf, (int)r.count * BLK);
        if (target != DISK && r.first <= SUPER && r.first + r.count > SUPER) {
            memcpy(super, &buf[(int)(SUPER - r.first) * BLK], BLK);
            memset(&buf[(int)(SUPER - r.first) * BLK], 0, BLK);
        }
        if (put(r.first * BLK, (unsigned)r.count * BLK) < 0) {
            printf("\nreimage: the disk will not take it; stopped\n");
            goto stop;
        }
    }
    if (target != DISK) {
        close(sock);
        memcpy(buf, super, BLK);
        if (put(SUPER * BLK, BLK) < 0)
            fail(target);
        if (close(disk) < 0)
            fail(target);
        printf("\n");
        return (0);
    }
    printf("\nreimage: done, starting the new system\n");
    fflush(stdout);
    sleep(2);
    reboot(RB_NOSYNC);
stop:
    if (target != DISK)
        exit(1);
    for (;;)
        sleep(60);
}

/* CRC-32, zlib's, four bits at a time.  -1 when there is no such file. */
static int
crcfile(path, crc)
    char *path;
    unsigned long *crc;
{
    static unsigned long tab[16];
    unsigned long c;
    int i, j, f, n;

    for (i = 0; i < 16; i++) {
        c = i;
        for (j = 0; j < 4; j++)
            c = c & 1 ? (c >> 1) ^ 0xEDB88320L : c >> 1;
        tab[i] = c;
    }
    if ((f = open(path, O_RDONLY)) < 0)
        return (-1);
    c = 0xFFFFFFFFL;
    while ((n = read(f, chk, RUN * BLK)) > 0)
        for (i = 0; i < n; i++) {
            c ^= (unsigned char)chk[i];
            c = (c >> 4) ^ tab[(int)c & 15];
            c = (c >> 4) ^ tab[(int)c & 15];
        }
    close(f);
    *crc = ~c;
    return (0);
}

/* Is path a file somebody has changed since the system put it there? */
static int
edited(path, was)
    char *path, *was;
{
    unsigned long now;

    if (*was == '-' || crcfile(path, &now) < 0)
        return (0);
    return (now != strtoul(was, (char **)0, 16));
}

static void
fail(what)
    char *what;
{
    fprintf(stderr, "\nreimage: %s: %s\n", what, strerror(errno));
    if (inside)
        umount(target);
    exit(1);
}

static void
room(where, need)
char *where;
long need;
{
    struct statfs fs;

    if (statfs(where, &fs) == 0 && fs.f_bavail < need) {
        fprintf(stderr, "reimage: %ld KB are needed on %s and %ld are free\n",
            need, fs.f_mntonname, fs.f_bavail);
        exit(1);
    }
}

/* -b.  What this machine takes along: what somebody changed in /etc, or put
 * there, and the files in /root and the homes whose names begin with a dot, ssh's
 * keys and a program's settings.  /etc/manifest says what they were.  The rest is
 * where it was, on the partition that the machine started from until now. */
static struct file {
    struct file *next;
    unsigned long crc;
    char name[1];
} *known;

static char *stay[] = {         /* the system's own, about one disk or one run */
    MANIFEST, REQUEST, "/etc/utmp", "/etc/wtmp", NULL
};

static void
learn()
{
    static char line[400];
    FILE *f;
    struct file *k;
    char *p, *w;
    int i;

    if ((f = fopen(MANIFEST, "r")) == NULL)
        return;                 /* then everything there is somebody's */
    while (fgets(line, sizeof line, f) != NULL) {
        if (line[0] != 'f' || (p = strchr(line, '/')) == NULL ||
            (strncmp(p, "/etc/", 5) != 0 && strncmp(p, "/root/", 6) != 0 &&
            strncmp(p, "/home/", 6) != 0))
            continue;
        p[strlen(p) - 1] = '\0';
        for (w = line, i = 0; i < 4; i++)       /* f mode uid gid crc size path */
            w = strchr(w, ' ') + 1;
        if ((k = (struct file *)malloc(sizeof *k + strlen(p))) == NULL)
            fail("memory");
        strcpy(k->name, p);
        k->crc = strtoul(w, (char **)0, 16);
        k->next = known;
        known = k;
    }
    fclose(f);
}

static void
take(from, to, st)
    char *from, *to;
    struct stat *st;
{
    struct timeval tv[2];
    int f, g, n;

    if ((f = open(from, O_RDONLY)) < 0)
        fail(from);
    if ((g = open(to, O_WRONLY | O_CREAT | O_TRUNC, 0600)) < 0)
        fail(to);
    while ((n = read(f, buf, RUN * BLK)) > 0)
        if (write(g, buf, n) != n)
            break;
    close(f);
    if (close(g) < 0 || n != 0)
        fail(to);
    chown(to, st->st_uid, st->st_gid);
    chmod(to, st->st_mode & 07777);
    tv[0].tv_sec = tv[1].tv_sec = st->st_mtime;
    tv[0].tv_usec = tv[1].tv_usec = 0;
    utimes(to, tv);
}

/* dots: 2, take what has a dot; 1, that in each directory here; 0, everything. */
static void
settings(from, dots)
    char *from;
    int dots;
{
    DIR *d;
    struct direct *e;
    struct stat st;
    struct file *k;
    char *p, *to;
    unsigned long mine, theirs;
    int i, there;

    if ((d = opendir(from)) == NULL)
        return;
    if ((p = malloc(2 * MAXPATHLEN)) == NULL)
        fail("memory");
    to = p + MAXPATHLEN;
    while ((e = readdir(d)) != NULL) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0 ||
            (dots == 2 && e->d_name[0] != '.') ||
            strlen(from) + strlen(e->d_name) + sizeof HERE + 6 > MAXPATHLEN)
            continue;
        sprintf(p, "%s/%s", from, e->d_name);
        sprintf(to, "%s%s", HERE, p);
        if (lstat(p, &st) < 0)
            continue;
        if ((st.st_mode & S_IFMT) == S_IFDIR) {
            if (mkdir(to, 0700) == 0) {
                chown(to, st.st_uid, st.st_gid);
                chmod(to, st.st_mode & 07777);
            }
            settings(p, dots == 1 ? 2 : 0);
            continue;
        }
        if ((st.st_mode & S_IFMT) != S_IFREG || dots == 1)
            continue;
        for (i = 0; stay[i] != NULL && strcmp(stay[i], p) != 0; i++)
            ;
        if (stay[i] != NULL)
            continue;
        for (k = known; k != NULL && strcmp(k->name, p) != 0; k = k->next)
            ;
        if (crcfile(p, &mine) < 0 || (k != NULL && k->crc == mine))
            continue;
        there = crcfile(to, &theirs) == 0;
        if (there && theirs == mine)
            continue;
        printf("    %s\n", p);
        if (there && (k == NULL || k->crc != theirs)) {
            sprintf(buf, "%s.new", to);
            if (rename(to, buf) == 0)
                printf("    %s.new, the new system's\n", p);
        }
        take(p, to, &st);
    }
    closedir(d);
    free(p);
}

/* The SD card's table, into sec or from it. */
static void
table(writing)
    int writing;
{
    int f;

    if ((f = open(CARD, writing ? O_RDWR : O_RDONLY)) < 0)
        fail(CARD);
    if ((writing ? write(f, sec, BLK) : read(f, sec, BLK)) != BLK || close(f) < 0)
        fail(CARD);
    if (writing)
        sync();
    else if (sec[510] != 0x55 || sec[511] != 0xAA) {
        fprintf(stderr, "reimage: %s has no partition table: fdisk(8)\n", CARD);
        exit(1);
    }
}

/* What is in partition n: 2 a system, whose build is left in whose; 1 no file
 * system; 0 something else; -1 it is in use. */
static int
look(n)
    int n;
{
    int what, f;

    part[9] = 'a' + n;
    if (mount(MOUNT_UFS, HERE, MNT_RDONLY, part) < 0)
        return (errno == EINVAL ? 1 : errno == EBUSY ? -1 : 0);
    what = access("/tmp/reimage.d/fgxunix", 0) == 0 ? 2 : 0;
    memset(whose, 0, sizeof whose);
    if ((f = open("/tmp/reimage.d/etc/build", O_RDONLY)) >= 0) {
        read(f, whose, sizeof whose - 1);
        close(f);
    }
    whose[strcspn(whose, "\n")] = '\0';
    if (umount(part) < 0)
        fail(part);
    return (what);
}

/* -b: where the image of size KB goes.  In disk's place if one was named, else
 * the first partition that has another system or nothing on it, else one more
 * after the others.  The root is never it.  Sets target. */
static void
choose(size, kb, yes)
    long size, kb;
    int yes;
{
    static char root[MNAMELEN];
    static unsigned char was[BLK];
    struct statfs fs;
    unsigned char *e;
    long end;
    int n, i, what;

    if (statfs("/", &fs) < 0)
        fail("/");
    strcpy(root, fs.f_mntfromname);
    table(0);
    mkdir(HERE, 0700);
    what = 0;
    if (target != DISK) {
        n = strncmp(target, CARD, 9) == 0 && strlen(target) == 10 ?
            target[9] - 'a' : -1;
        if (n < 0 || n > 3 || ENTRY(n)[4] != FGX) {
            fprintf(stderr, "reimage: %s is no FGX partition of the SD card\n",
                target);
            exit(1);
        }
        part[9] = 'a' + n;
        if (strcmp(part, root) == 0) {
            fprintf(stderr, "reimage: the system runs from %s\n", root);
            exit(1);
        }
        if ((what = look(n)) < 0) {
            fprintf(stderr, "reimage: %s is in use\n", target);
            exit(1);
        }
    } else {
        for (n = 0; n < 4; n++) {
            part[9] = 'a' + n;
            if (ENTRY(n)[4] == FGX && strcmp(part, root) != 0 &&
                (what = look(n)) > 0)
                break;
        }
        if (n == 4)
            for (n = 0; n < 4 && ENTRY(n)[4] != 0; n++)
                ;
        if (n == 4) {
            fprintf(stderr, "reimage: %s has four partitions and none for a "
                "system: name one with -d\n", CARD);
            exit(1);
        }
    }
    part[9] = 'a' + n;
    target = part;
    e = ENTRY(n);
    printf("The system on %s goes on running while the new one, %ld KB,\n"
        "is written on %s.  Then the machine restarts from that.\n",
        root, kb, target);
    if (e[4] == 0)
        printf("%s is made for it where no partition is now.", target);
    else
        printf("What is on %s now will be gone: %s%s.", target,
            what == 2 ? "the system " : what == 1 ? "no file system" : "files",
            what == 2 ? whose : "");
    if (!yes) {
        printf("  Go ahead? ");
        fflush(stdout);
        if (fgets(buf, BLK, stdin) == NULL || (buf[0] != 'y' && buf[0] != 'Y'))
            exit(1);
    } else
        printf("\n");
    if (e[4] != 0)
        return;

    for (end = ALIGN, i = 0; i < 4; i++)
        if (ENTRY(i)[4] != 0 && START(ENTRY(i)) + SIZE(ENTRY(i)) > end)
            end = START(ENTRY(i)) + SIZE(ENTRY(i));
    memcpy(was, sec, BLK);
    memset(e, 0, 16);
    e[1] = e[5] = 0xFE;         /* no cylinders: only the sectors count */
    e[2] = e[3] = e[6] = e[7] = 0xFF;
    e[4] = FGX;
    START(e) = (end + ALIGN - 1) / ALIGN * ALIGN;
    SIZE(e) = size * 2 > ROOM ? size * 2 : ROOM;
    table(1);
    if ((disk = open(target, O_RDONLY)) < 0 ||
        lseek(disk, SIZE(e) * 512 - BLK, 0) < 0 || read(disk, chk, BLK) != BLK) {
        memcpy(sec, was, BLK);
        table(1);
        fprintf(stderr, "reimage: %s has no room for another %ld MB\n", CARD,
            (size * 2 > ROOM ? size * 2 : ROOM) / 2048);
        exit(1);
    }
    close(disk);
}

/* -b: the image is on target.  Look at it, give it what this machine takes
 * along, and make it the one to start from. */
static void
start()
{
    int n;

    /* -p: it says with its exit status that something is wrong; -f: look even
     * if the image says that it is clean */
    sprintf(buf, "/sbin/fsck -p -f %s", target);
    if (system(buf) != 0) {
        fprintf(stderr, "reimage: %s is not good; the machine starts as before\n",
            target);
        exit(1);
    }
    if (mount(MOUNT_UFS, HERE, 0, target) < 0)
        fail(target);
    inside = 1;
    printf("Your settings go along:\n");
    learn();
    settings("/etc", 0);
    settings("/root", 2);
    settings("/home", 1);
    n = access("/tmp/reimage.d/fgxunix", 0);
    inside = 0;
    if (umount(target) < 0)
        fail(target);
    rmdir(HERE);
    if (n < 0) {
        fprintf(stderr, "reimage: that is no system, it has no /fgxunix; "
            "the machine starts as before\n");
        exit(1);
    }
    table(0);
    for (n = 0; n < 4; n++)
        ENTRY(n)[0] = target[9] == 'a' + n ? 0x80 : 0;
    table(1);
    printf("The machine starts from %s now.  The system before it is as it was:\n"
        "fdisk -a makes that the one again, here or, if this one does not start,\n"
        "from the SmartPort disk, with C held down while the machine starts.\n",
        target);
    fflush(stdout);
    execl("/sbin/reboot", "reboot", (char *)0);
    fail("/sbin/reboot");       /* -b's: the mark is set already */
}

#define NARG 7

static void
update()
{
    static char line[400], tmp[300];
    char *w[NARG], *p;
    struct statfs fs;
    struct timeval tv[2];
    long left, got, said;
    int n, f, k, restart, placing;

    if ((mani = open(MANIFEST, O_RDONLY)) < 0)
        fail(MANIFEST);
    left = lseek(mani, 0L, 2);
    /* This system can make a device: the server sends them only then. */
    sprintf(req, "POST / HTTP/1.0\r\nHost: %s:%s\r\nContent-Length: %ld\r\n%s\r\n",
        host, port, left, mknod(MANIFEST, S_IFCHR, 0) < 0 && errno == ENOSYS ?
        "" : "Devices: yes\r\n");
    signal(SIGPIPE, SIG_IGN);
    if (fetch() < 0)
        exit(1);
    got = said = 0;
    restart = placing = 0;
    for (;;) {
        for (n = 0;; n++) {
            if (n >= sizeof line - 1) {
                fprintf(stderr, "reimage: the server sent nonsense\n");
                exit(1);
            }
            get(&line[n], 1);
            if (line[n] == '\n')
                break;
        }
        line[n] = '\0';
        if (line[0] == '#') {
            printf("%s\n", line + 2);
            continue;
        }
        if (line[0] == '!') {
            fprintf(stderr, "reimage: %s\n", line + 2);
            exit(1);
        }
        for (n = 0, p = line; n < NARG && p != NULL; n++) {
            w[n] = p;
            if ((p = strchr(p, ' ')) != NULL)
                *p++ = '\0';
        }
        p = w[n - 1];                   /* the path is always last */
        if (strlen(p) > sizeof tmp - 5)
            continue;
        sprintf(tmp, "%s.upd", p);
        if (strchr("mhlcbx", line[0]) != NULL && !placing) {
            /* everything is here: from now on it is finished, not left */
            placing = 1;
            signal(SIGINT, SIG_IGN);
            signal(SIGQUIT, SIG_IGN);
            signal(SIGTSTP, SIG_IGN);
            signal(SIGHUP, SIG_IGN);
            signal(SIGTERM, SIG_IGN);
            printf("\r%ld KB, putting them in place\n", got / 1024);
            fflush(stdout);
        }
        switch (line[0]) {
        case 's':
            left = atol(w[1]);
            if (n == 4) {               /* the second place may be the first */
                static char root[MNAMELEN];

                if (statfs("/", &fs) == 0)
                    strcpy(root, fs.f_mntonname);
                if (statfs(w[2], &fs) == 0 && strcmp(root, fs.f_mntonname) != 0)
                    room(w[2], atol(w[3]));
                else
                    left += atol(w[3]);
            }
            room("/", left);
            break;
        case 'd':
            if (mkdir(p, 0755) < 0 && errno != EEXIST)
                fail(p);
            chown(p, atoi(w[2]), atoi(w[3]));
            chmod(p, (int)strtol(w[1], (char **)0, 8));
            break;
        case 'f':
            unlink(tmp);
            if ((f = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0600)) < 0)
                fail(tmp);
            for (left = atol(w[5]); left > 0; left -= k) {
                k = left > RUN * BLK ? RUN * BLK : (int)left;
                get(buf, k);
                if (write(f, buf, k) != k)
                    fail(tmp);
                got += k;
                if (got - said >= 65536L) {
                    printf("\r%ld KB", got / 1024);
                    fflush(stdout);
                    said = got;
                }
            }
            if (close(f) < 0)
                fail(tmp);
            chown(tmp, atoi(w[2]), atoi(w[3]));
            chmod(tmp, (int)strtol(w[1], (char **)0, 8));
            tv[0].tv_sec = tv[1].tv_sec = atol(w[4]);
            tv[0].tv_usec = tv[1].tv_usec = 0;
            utimes(tmp, tv);
            break;
        case 'm':
            if (edited(p, w[1])) {
                sprintf(buf, "%s.new", p);
                printf("kept your %s; the new one is %s\n", p, buf);
                p = buf;
            }
            if (rename(tmp, p) < 0)
                perror(p);
            break;
        case 'h':
        case 'l':
            unlink(tmp);
            if ((line[0] == 'h' ? link(w[1], tmp) : symlink(w[1], tmp)) < 0 ||
                rename(tmp, p) < 0)
                perror(p);
            break;
        case 'c':
        case 'b':
            unlink(tmp);
            if (mknod(tmp, line[0] == 'c' ? S_IFCHR : S_IFBLK, atoi(w[4])) < 0)
                perror(p);
            else {
                chown(tmp, atoi(w[2]), atoi(w[3]));
                chmod(tmp, (int)strtol(w[1], (char **)0, 8));
                if (rename(tmp, p) < 0)
                    perror(p);
            }
            break;
        case 'x':
            if (edited(p, w[1]))
                printf("kept your %s, which the system no longer has\n", p);
            else if (unlink(p) < 0)
                rmdir(p);
            break;
        case 'r':
            restart = 1;
            break;
        case '.':
            close(sock);
            close(mani);        /* renamed over: open at a restart, it is lost */
            sync();
            if (!restart) {
                printf("done\n");
                exit(0);
            }
            /* Not /sbin/reboot: it may be new, and the libc in memory old. */
            printf("done, and the system restarts to use them\n");
            fflush(stdout);
            sleep(2);
            kill(1, SIGTSTP);
            kill(-1, SIGTERM);
            sleep(3);
            sync();
            reboot(RB_AUTOBOOT);
            fail("reboot");
        default:
            fprintf(stderr, "reimage: the server sent nonsense\n");
            exit(1);
        }
    }
}

main(argc, argv)
    int argc;
    char **argv;
{
    FILE *f;
    struct head h;
    struct statfs fs;
    int ok, writing, some, yes;

    if (argc > 1 && strcmp(argv[1], "-b") == 0) {
        beside = 1;
        argc--;
        argv++;
    }
    if ((yes = beside && argc > 1 && strcmp(argv[1], "-y") == 0) != 0) {
        argc--;
        argv++;
    }
    if (argc == 5 && strcmp(argv[1], "-d") == 0) {
        target = argv[2];
        argc -= 2;
        argv += 2;
    }
    if ((some = argc == 4 && !beside && strcmp(argv[1], "-u") == 0) != 0) {
        argc--;
        argv++;
    }
    writing = argc == 2 && !beside && strcmp(argv[1], "-r") == 0;
    if (!writing && (argc != 3 || atol(argv[2]) <= 0 ||
        atol(argv[2]) > 65535L || strlen(argv[1]) >= sizeof host ||
        strlen(argv[2]) >= sizeof port)) {
        fprintf(stderr,
            "usage: reimage [-u | -d disk | -b [-y] [-d disk]] host port\n");
        exit(1);
    }
    if (geteuid() != 0) {
        fprintf(stderr, "reimage: you must be root\n");
        exit(1);
    }
    if ((buf = malloc(RUN * BLK)) == NULL || (chk = malloc(RUN * BLK)) == NULL) {
        fprintf(stderr, "reimage: no memory\n");
        exit(1);
    }
    if (writing) {
        /* The request goes first: one that fails is not tried at each boot. */
        if ((f = fopen(REQUEST, "r")) == NULL)
            exit(0);
        ok = fscanf(f, "%127s %7s", host, port) == 2;
        fclose(f);
        unlink(REQUEST);
        if (!ok) {
            fprintf(stderr, "reimage: %s makes no sense\n", REQUEST);
            exit(1);
        }
    } else {
        strcpy(host, argv[1]);
        strcpy(port, argv[2]);
    }
    sprintf(req, "GET / HTTP/1.0\r\nHost: %s:%s\r\n\r\n", host, port);
    if (resolve() < 0)
        exit(1);
    if (some)
        update();
    if (beside) {
        if (fetch() < 0 || !image(&h))
            exit(1);
        close(sock);
        choose(h.size, h.send, yes);
    }
    if (target != DISK)
        writing = 1;
    else if (!writing && statfs("/", &fs) == 0 &&
        strcmp(fs.f_mntfromname, ROOT) != 0) {
        fprintf(stderr, "reimage: the system runs from %s, not %s: use -b, "
            "-u, or -d %s\n", fs.f_mntfromname, ROOT, DISK);
        exit(1);
    }
    if ((disk = open(target, writing ? O_RDWR : O_RDONLY)) < 0) {
        perror(target);
        exit(1);
    }
    if (writing) {
        if (carryout() < 0)
            exit(1);
        if (beside)
            start();
        printf("reimage: done\n");
        exit(0);
    }

    if (fetch() < 0 || !sane(&h))
        exit(1);
    close(sock);
    if ((f = fopen(REQUEST, "w")) == NULL) {
        perror(REQUEST);
        exit(1);
    }
    fprintf(f, "%s %s\n", host, port);
    if (fclose(f) != 0) {
        perror(REQUEST);
        unlink(REQUEST);
        exit(1);
    }
    printf("The system will restart and replace this disk with the image at\n");
    printf("%s port %s, %ld KB.\n", host, port, h.send);
    fflush(stdout);
    execl("/sbin/reboot", "reboot", (char *)0);
    perror("/sbin/reboot");
    unlink(REQUEST);
    exit(1);
}
