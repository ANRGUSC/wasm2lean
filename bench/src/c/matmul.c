// @export matmul(small:36,small:36,ptr:36,u3)
// @export trace(small:36,u3)
// @export transpose(ptr:36,u3)
void matmul(const int *a, const int *b, int *c, int n) { for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { int s = 0; for (int k = 0; k < n; k++) s += a[i * n + k] * b[k * n + j]; c[i * n + j] = s; } }
int trace(const int *a, int n) { int t = 0; for (int i = 0; i < n; i++) t += a[i * n + i]; return t; }
void transpose(int *a, int n) { for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { int t = a[i * n + j]; a[i * n + j] = a[j * n + i]; a[j * n + i] = t; } }
