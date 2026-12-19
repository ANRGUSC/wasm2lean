// word frequencies of standard input with a chained hash table
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
struct ent { char *w; int n; struct ent *next; };
#define NB 64
static struct ent *tab[NB];
static unsigned hash(const char *s) { unsigned h = 2166136261u; while (*s) h = (h ^ (unsigned char)*s++) * 16777619u; return h; }
static void add(const char *w) {
  unsigned b = hash(w) % NB;
  for (struct ent *e = tab[b]; e; e = e->next) if (strcmp(e->w, w) == 0) { e->n++; return; }
  struct ent *e = malloc(sizeof *e);
  e->w = strdup(w); e->n = 1; e->next = tab[b]; tab[b] = e;
}
static int cmp(const void *a, const void *b) {
  const struct ent *x = *(struct ent *const *)a, *y = *(struct ent *const *)b;
  if (x->n != y->n) return y->n - x->n;
  return strcmp(x->w, y->w);
}
int main(int argc, char **argv) {
  int top = argc > 1 ? atoi(argv[1]) : 5;
  char w[64]; int len = 0, c, total = 0;
  do {
    c = getchar();
    if (c != EOF && isalpha(c)) { if (len < 63) w[len++] = (char)tolower(c); }
    else if (len) { w[len] = 0; add(w); total++; len = 0; }
  } while (c != EOF);
  int n = 0;
  for (int b = 0; b < NB; b++) for (struct ent *e = tab[b]; e; e = e->next) n++;
  struct ent **all = malloc((size_t)(n ? n : 1) * sizeof *all);
  int k = 0;
  for (int b = 0; b < NB; b++) for (struct ent *e = tab[b]; e; e = e->next) all[k++] = e;
  qsort(all, (size_t)n, sizeof *all, cmp);
  printf("%d words, %d distinct\n", total, n);
  for (int i = 0; i < n && i < top; i++) printf("%4d %s\n", all[i]->n, all[i]->w);
  return 0;
}
