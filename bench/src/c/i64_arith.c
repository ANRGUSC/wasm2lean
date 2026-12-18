// @export mul64(i64,i64)
// @export udiv64(i64,i64)
// @export sdiv64(i64,i64)
// @export srem64(i64,i64)
// @export shifts64(i64,i32)
// @export cmp64(i64,i64)
typedef long long i64; typedef unsigned long long u64;
u64 mul64(u64 a, u64 b) { return a * b + (a ^ b); }
u64 udiv64(u64 a, u64 b) { return a / b; }
i64 sdiv64(i64 a, i64 b) { return a / b; }
i64 srem64(i64 a, i64 b) { return a % b; }
u64 shifts64(u64 a, unsigned s) { s &= 63; return (a << s) ^ (a >> s) ^ (u64)((i64)a >> s); }
int cmp64(i64 a, i64 b) { return (a < b) + 2 * ((u64)a < (u64)b) + 4 * (a == b); }
