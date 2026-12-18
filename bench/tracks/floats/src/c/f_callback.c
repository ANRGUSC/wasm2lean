// @export apply(u5,f64)
// @export map_arr(f64s:8,u8,u5)
// @export compose(u5,u5,fr:-10:10)
// @export fold32(f32s:8,u8,u3)
typedef double (*fn1)(double);
static double f_sq(double x) { return x * x; }
static double f_half(double x) { return x * 0.5; }
static double f_inc(double x) { return x + 1.0; }
static double f_rec(double x) { return 1.0 / x; }
static double f_abs(double x) { return __builtin_fabs(x); }
static double f_rt(double x) { return __builtin_sqrt(x); }
static const fn1 table[6] = { f_sq, f_half, f_inc, f_rec, f_abs, f_rt };
double apply(unsigned k, double x) { return table[k % 6](x); }
void map_arr(double *a, int n, unsigned k) { fn1 f = table[k % 6]; for (int i = 0; i < n; i++) a[i] = f(a[i]); }
double compose(unsigned k, unsigned j, double x) { return table[k % 6](table[j % 6](x)); }
typedef float (*fn2)(float, float);
static float g_add(float a, float b) { return a + b; }
static float g_mul(float a, float b) { return a * b; }
static float g_max(float a, float b) { return a > b ? a : b; }
static const fn2 table2[3] = { g_add, g_mul, g_max };
float fold32(const float *a, int n, unsigned k) { fn2 f = table2[k % 3]; float acc = k % 3 == 1 ? 1.0f : 0.0f; for (int i = 0; i < n; i++) acc = f(acc, a[i]); return acc; }
