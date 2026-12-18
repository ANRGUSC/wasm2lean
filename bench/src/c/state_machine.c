// @export valid_number(str:8)
// @export balanced(str:16)
// @export run_length(str:30)
int valid_number(const char *s) {
  int st = 0;
  for (; *s; s++) { char c = *s;
    switch (st) {
      case 0: if (c == '-' || c == '+') st = 1; else if (c >= '0' && c <= '9') st = 2; else return 0; break;
      case 1: if (c >= '0' && c <= '9') st = 2; else return 0; break;
      case 2: if (c == '.') st = 3; else if (!(c >= '0' && c <= '9')) return 0; break;
      case 3: if (c >= '0' && c <= '9') st = 4; else return 0; break;
      case 4: if (!(c >= '0' && c <= '9')) return 0; break;
    } }
  return st == 2 || st == 4;
}
int balanced(const char *s) { int d = 0; for (; *s; s++) { if (*s == '(') d++; else if (*s == ')') { if (--d < 0) return 0; } } return d == 0; }
int run_length(const char *s) { int best = 0, cur = 0; char prev = 0; for (; *s; s++) { if (*s == prev) cur++; else { cur = 1; prev = *s; } if (cur > best) best = cur; } return best; }
