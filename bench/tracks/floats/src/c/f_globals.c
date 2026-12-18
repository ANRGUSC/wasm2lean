// @export acc_add(f64)
// @export acc_get()
// @export ema_update(f32)
// @export counter_scale(i32)
static double acc = 0.5;
static float ema = 1.0f;
static int count = 0;
static const double weights[4] = { 0.1, 0.2, 0.3, 0.4 };
double acc_add(double x) { acc += x * weights[count & 3]; count++; return acc; }
double acc_get(void) { return acc + (double)count; }
float ema_update(float x) { ema = 0.875f * ema + 0.125f * x; ema = 0.875f * ema + 0.125f * x; return ema; }
double counter_scale(int k) { count += k; return (double)count * weights[k & 3]; }
