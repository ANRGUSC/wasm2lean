// @export is_even(u40)
// @export is_odd(u40)
// @export hofstadter_f(u30)
int is_odd(unsigned n);
int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }
unsigned hofstadter_m(unsigned n);
unsigned hofstadter_f(unsigned n) { return n == 0 ? 1 : n - hofstadter_m(hofstadter_f(n - 1)); }
unsigned hofstadter_m(unsigned n) { return n == 0 ? 0 : n - hofstadter_f(hofstadter_m(n - 1)); }
