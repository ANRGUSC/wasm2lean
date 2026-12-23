// @export fill_tab(i32)
// @export lookup_sum(ptr:64,u64)
static unsigned char tab[256];
int fill_tab(int k) { for (int i = 0; i < 256; i++) tab[i] = (unsigned char)(i * k + 7); int s = 0; for (int i = 0; i < 256; i++) s += tab[i]; return s; }
int lookup_sum(const unsigned char *a, int n) { fill_tab(5); int s = 0; for (int i = 0; i < n; i++) s += tab[a[i]]; return s; }
