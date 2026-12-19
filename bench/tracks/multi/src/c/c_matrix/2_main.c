__attribute__((import_module("linalg"), import_name("matmul"))) void matmul(const int *a, const int *b, int *c, int n);
__attribute__((import_module("linalg"), import_name("trace"))) int trace(const int *a, int n);
__attribute__((import_module("linalg"), import_name("transpose"))) void transpose(int *a, int n);
static int A[64], B[64], T[64];
static void fill(int n, int seed) {
  for (int i = 0; i < n * n; i++) { seed = seed * 69069 + 1; A[i] = (seed >> 20) % 10; B[i] = i % (n + 1) == 0; }
}
/* A to the power p, by repeated multiplication in the other module */
__attribute__((export_name("power_trace"))) int power_trace(int n, int p, int seed) {
  if (n > 8) n = 8;
  fill(n, seed);
  for (int i = 0; i < p; i++) { matmul(B, A, T, n); for (int k = 0; k < n * n; k++) B[k] = T[k]; }
  return trace(B, n);
}
/* trace(A * transpose(A)) is the sum of squares of the entries */
__attribute__((export_name("gram"))) int gram(int n, int seed) {
  if (n > 8) n = 8;
  fill(n, seed);
  int ss = 0;
  for (int i = 0; i < n * n; i++) { B[i] = A[i]; ss += A[i] * A[i]; }
  transpose(B, n);
  matmul(A, B, T, n);
  return trace(T, n) - ss;
}
