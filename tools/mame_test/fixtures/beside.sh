# beside.sh -- reimage(8) -b on an SD card, for tests/mmcbeside.json.  The image is
# this machine's own httpd's: build/beside.img, a volume with two files and no kernel.
echo 'http stream tcp nowait root /sbin/httpd httpd' >> /etc/inetd.conf
/sbin/inetd
sleep 2
echo "10.1.2.3 mine" >> /etc/hosts
mkdir /root/.ssh; echo "my key" > /root/.ssh/authorized_keys
B="reimage -b"
$B 127.0.0.1 9; echo "BS nobody RC=$?"
echo n | $B 127.0.0.1 80; echo "BS no RC=$?"
fdisk /dev/mmc0 | grep -c mmc0b
$B -y 127.0.0.1 80; echo "BS kernel RC=$?"
$B -y -d /dev/mmc0a 127.0.0.1 80; echo "BS root RC=$?"
$B -y -d /dev/mmc0d 127.0.0.1 80; echo "BS none RC=$?"
mount -r /dev/mmc0b /mnt
$B -y -d /dev/mmc0b 127.0.0.1 80; echo "BS used RC=$?"
cat /mnt/etc/build /mnt/etc/hosts.new /mnt/root/.ssh/authorized_keys
tail -1 /mnt/etc/hosts
ls -a /mnt/etc
umount /dev/mmc0b
fsck -n /dev/mmc0b | tail -1
fdisk /dev/mmc0
echo BSDONE
