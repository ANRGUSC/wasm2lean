// a calculator for the expression given as arguments: + - * / % ( ), 64-bit integers
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
static const char *p;
static int failed;
static long long expr(void);
static void skip(void) { while (*p == ' ') p++; }
static long long atom(void) {
  skip();
  if (*p == '(') { p++; long long v = expr(); skip(); if (*p == ')') p++; else failed = 1; return v; }
  if (*p == '-') { p++; return -atom(); }
  if (!isdigit((unsigned char)*p)) { failed = 1; return 0; }
  long long v = 0;
  while (isdigit((unsigned char)*p)) v = v * 10 + (*p++ - '0');
  return v;
}
static long long term(void) {
  long long v = atom();
  for (;;) {
    skip();
    char op = *p;
    if (op != '*' && op != '/' && op != '%') return v;
    p++;
    long long r = atom();
    if (op == '*') v *= r;
    else if (r == 0) { fprintf(stderr, "division by zero\n"); exit(2); }
    else if (op == '/') v /= r; else v %= r;
  }
}
static long long expr(void) {
  long long v = term();
  for (;;) {
    skip();
    if (*p == '+') { p++; v += term(); }
    else if (*p == '-') { p++; v -= term(); }
    else return v;
  }
}
int main(int argc, char **argv) {
  char line[512] = "";
  for (int i = 1; i < argc; i++) { strncat(line, argv[i], sizeof line - strlen(line) - 2); strcat(line, " "); }
  p = line;
  long long v = expr();
  skip();
  if (failed || *p) { fprintf(stderr, "syntax error near \"%s\"\n", p); return 1; }
  printf("%lld\n", v);
  return 0;
}
