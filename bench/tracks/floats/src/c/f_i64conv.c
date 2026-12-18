// @export ns_to_s(i64)
// @export s_to_ns(fr:-1000000:1000000)
// @export u64_avg(i64,i64)
// @export big_round(f64)
// @export exact_int(i64)
double ns_to_s(long long ns) { return (double)ns / 1e9; }
long long s_to_ns(double s) { return (long long)(s * 1e9); }
double u64_avg(unsigned long long a, unsigned long long b) { return ((double)a + (double)b) / 2.0; }
double big_round(double x) { return x + 9007199254740992.0 - 9007199254740992.0; }
int exact_int(long long x) { return (long long)(double)(x >> 11) == (x >> 11); }
