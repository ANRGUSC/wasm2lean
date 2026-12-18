// @export fold_sum(small:64,u16)
// @export fold_max(small:64,r:1:16)
// @export sort_by(ptr:64,u16,u1)
typedef int (*folder)(int, int);
static int fold(const int *a, int n, int init, folder f) { int acc = init; for (int i = 0; i < n; i++) acc = f(acc, a[i]); return acc; }
static int add(int a, int b) { return a + b; }
static int mx(int a, int b) { return a > b ? a : b; }
int fold_sum(const int *a, int n) { return fold(a, n, 0, add); }
int fold_max(const int *a, int n) { return fold(a + 1, n - 1, a[0], mx); }
typedef int (*cmp)(int, int);
static int asc(int a, int b) { return a < b; }
static int desc(int a, int b) { return a > b; }
void sort_by(int *a, int n, int d) { cmp c = d ? desc : asc; for (int i = 1; i < n; i++) { int k = a[i]; int j = i - 1; while (j >= 0 && c(k, a[j])) { a[j + 1] = a[j]; j--; } a[j + 1] = k; } }
