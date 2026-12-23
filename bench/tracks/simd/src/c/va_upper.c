// @export upper(str:70,u70)
// @export swapcase(ptr:80,u80)
void upper(char *s, int n) { for (int i = 0; i < n; i++) { char c = s[i]; s[i] = c >= 'a' && c <= 'z' ? c - 32 : c; } }
void swapcase(unsigned char *s, int n) { for (int i = 0; i < n; i++) { unsigned char c = s[i]; unsigned char l = (unsigned char)((c | 32) - 'a'); s[i] = l < 26 ? c ^ 32 : c; } }
