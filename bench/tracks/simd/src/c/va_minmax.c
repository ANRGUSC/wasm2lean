// @export range(ptr:160,r:1:40)
// @export clip(ptr:160,u40,i32,i32)
int range(const int *a, int n) { int lo = a[0], hi = a[0]; for (int i = 1; i < n; i++) { if (a[i] < lo) lo = a[i]; if (a[i] > hi) hi = a[i]; } return hi - lo; }
void clip(int *a, int n, int lo, int hi) { for (int i = 0; i < n; i++) { int v = a[i]; v = v < lo ? lo : v; v = v > hi ? hi : v; a[i] = v; } }
