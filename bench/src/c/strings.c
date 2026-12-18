// @export my_strlen(str:40)
// @export my_strcmp(str:6,str:6)
// @export count_char(str:40,r:32:126)
// @export first_index(str:40,r:32:126)
unsigned my_strlen(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }
int my_strcmp(const char *a, const char *b) { while (*a && *a == *b) { a++; b++; } return (unsigned char)*a - (unsigned char)*b; }
unsigned count_char(const char *s, int c) { unsigned n = 0; for (; *s; s++) if (*s == c) n++; return n; }
int first_index(const char *s, int c) { for (int i = 0; s[i]; i++) if (s[i] == c) return i; return -1; }
