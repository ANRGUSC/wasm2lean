// @export rb_run(i32,u60)
// @export rb_sum_after(i32,u40)
#define CAP 16
static int buf[CAP]; static unsigned head, tail, size;
static void reset(void) { head = tail = size = 0; }
static int push(int v) { if (size == CAP) return 0; buf[tail] = v; tail = (tail + 1) % CAP; size++; return 1; }
static int pop(int *out) { if (size == 0) return 0; *out = buf[head]; head = (head + 1) % CAP; size--; return 1; }
int rb_run(unsigned seed, int steps) { reset(); int acc = 0; for (int i = 0; i < steps; i++) { seed = seed * 1103515245u + 12345u; if ((seed >> 16) & 1) { acc += push((int)(seed >> 8)); } else { int v; if (pop(&v)) acc ^= v; } } return acc + (int)size; }
int rb_sum_after(unsigned seed, int n) { reset(); for (int i = 0; i < n; i++) { seed = seed * 1103515245u + 12345u; push((int)(seed >> 20)); } int s = 0, v; while (pop(&v)) s += v; return s; }
