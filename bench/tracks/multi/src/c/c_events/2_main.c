typedef void (*handler_t)(int);
__attribute__((import_module("queue"), import_name("subscribe"))) void subscribe(int kind, handler_t h);
__attribute__((import_module("queue"), import_name("post"))) void post(int kind, int payload);
__attribute__((import_module("queue"), import_name("drain"))) int drain(void);
static int acc, steps;
/* the Collatz map as two event kinds */
static void on_even(int n) { steps++; acc += n; if (n > 1) post((n / 2) & 1, n / 2); }
static void on_odd(int n) { steps++; acc ^= n; if (n > 1) post(0, 3 * n + 1); }
static void on_fan(int n) { for (int i = 0; i < n; i++) post(i & 1, i + 1); }
__attribute__((export_name("collatz"))) int collatz(int n) {
  subscribe(0, on_even); subscribe(1, on_odd);
  post(n & 1, n);
  int d = drain();
  return steps * 1000000 + (acc & 0xffff) * 10 + (d == steps);
}
__attribute__((export_name("fan"))) int fan(int n) {
  subscribe(0, on_even); subscribe(1, on_odd); subscribe(2, on_fan);
  post(2, n);
  return drain() + (acc & 0xff) * 1000;
}
__attribute__((export_name("unhandled"))) int unhandled(int n) { for (int i = 0; i < n; i++) post(5, i); return drain(); }
