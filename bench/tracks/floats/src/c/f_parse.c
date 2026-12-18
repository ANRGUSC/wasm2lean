// @export parse_decimal(str:12)
// @export fmt_fixed(fr:0:99999,ptr:16)
// @export count_digits(fr:0:1000000000)
double parse_decimal(const char *s) {
  double v = 0.0, scale = 1.0; int neg = 0, seen_dot = 0;
  if (*s == '-') { neg = 1; s++; }
  for (; *s; s++) {
    if (*s == '.' && !seen_dot) { seen_dot = 1; continue; }
    if (*s < '0' || *s > '9') break;
    v = v * 10.0 + (double)(*s - '0');
    if (seen_dot) scale *= 10.0;
  }
  v /= scale;
  return neg ? -v : v;
}
int fmt_fixed(double x, char *out) {
  int n = 0; unsigned ip = (unsigned)x; double fp = x - (double)ip;
  char tmp[10]; int k = 0;
  do { tmp[k++] = (char)('0' + ip % 10); ip /= 10; } while (ip && k < 10);
  while (k) out[n++] = tmp[--k];
  out[n++] = '.';
  for (int i = 0; i < 3; i++) { fp *= 10.0; int d = (int)fp; out[n++] = (char)('0' + d); fp -= (double)d; }
  return n;
}
int count_digits(double x) { int n = 1; while (x >= 10.0 && n < 400) { x /= 10.0; n++; } return n; }
