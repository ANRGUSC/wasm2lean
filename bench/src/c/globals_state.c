// @export next_id()
// @export bump(i32)
// @export accumulate(u30)
static int counter = 100;
static long long total;
int next_id(void) { return counter++; }
int bump(int by) { counter += by; return counter; }
long long accumulate(int n) { for (int i = 1; i <= n; i++) { total += (long long)i * next_id(); } return total; }
