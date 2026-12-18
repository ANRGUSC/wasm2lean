// raw descriptors: open, pwrite, pread, lseek, ftruncate
#include <stdio.h>
#include <fcntl.h>
#include <unistd.h>
#include <string.h>
#include <errno.h>
int main(void) {
  int fd = open("raw.bin", O_RDWR | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) { printf("open: %s\n", strerror(errno)); return 1; }
  const char *msg = "0123456789abcdefghij";
  if (write(fd, msg, 20) != 20) { printf("write: %s\n", strerror(errno)); return 1; }
  if (pwrite(fd, "XYZ", 3, 5) != 3) { printf("pwrite: %s\n", strerror(errno)); return 1; }
  char buf[32] = {0};
  ssize_t n = pread(fd, buf, 10, 3);
  printf("pread(10 at 3) = %zd: %s\n", n, buf);
  printf("position is still %lld\n", (long long)lseek(fd, 0, SEEK_CUR));
  if (ftruncate(fd, 8) != 0) { printf("ftruncate: %s\n", strerror(errno)); return 1; }
  printf("size after truncate: %lld\n", (long long)lseek(fd, 0, SEEK_END));
  lseek(fd, 0, SEEK_SET);
  memset(buf, 0, sizeof buf);
  n = read(fd, buf, sizeof buf - 1);
  printf("read %zd: %s\n", n, buf);
  close(fd);
  if (close(fd) != 0) printf("second close: %s\n", strerror(errno));
  if (read(fd, buf, 1) < 0) printf("read after close: %s\n", strerror(errno));
  return 0;
}
