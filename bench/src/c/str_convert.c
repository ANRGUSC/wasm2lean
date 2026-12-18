// @export to_upper(str:40)
// @export hex_digit(u40)
// @export count_words(str:60)
void to_upper(char *s) { for (; *s; s++) if (*s >= 'a' && *s <= 'z') *s -= 32; }
int hex_digit(int v) { return v < 10 ? '0' + v : v < 16 ? 'a' + v - 10 : -1; }
int count_words(const char *s) { int n = 0, in = 0; for (; *s; s++) { if (*s == ' ') in = 0; else if (!in) { in = 1; n++; } } return n; }
