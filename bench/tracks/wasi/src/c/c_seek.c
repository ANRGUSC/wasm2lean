// fseek, ftell, rewind; overwrite in the middle of a file
#include <stdio.h>
int main(void) {
  FILE *f = fopen("seek.bin", "w+");
  if (!f) { perror("open"); return 1; }
  for (int i = 0; i < 100; i++) fputc('a' + i % 26, f);
  printf("position after writing: %ld\n", ftell(f));
  fseek(f, 10, SEEK_SET);
  fputs("[HERE]", f);
  printf("position after overwrite: %ld\n", ftell(f));
  fseek(f, -5, SEEK_END);
  char tail[8] = {0};
  size_t n = fread(tail, 1, 5, f);
  printf("last %zu bytes: %s\n", n, tail);
  fseek(f, 0, SEEK_END);
  long size = ftell(f);
  rewind(f);
  char head[24] = {0};
  fread(head, 1, 20, f);
  printf("size %ld, head: %s\n", size, head);
  fseek(f, 5, SEEK_CUR);
  printf("position: %ld, next byte: %c\n", ftell(f), fgetc(f));
  if (fseek(f, -1000, SEEK_SET) != 0) printf("seek before the start refused\n");
  fclose(f);
  return 0;
}
