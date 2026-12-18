// @export fib_memo(u40)
// @export count_set(u60,r:1:7)
var memo: [48]u64 = @splat(0);
var flags: [64]u8 = @splat(0);
export fn fib_memo(n: u32) u64 { memo[0] = 0; memo[1] = 1; var i: u32 = 2; while (i <= n) : (i += 1) { memo[i] = memo[i - 1] +% memo[i - 2]; } return memo[n]; }
export fn count_set(n: u32, step: u32) u32 {
    var i: u32 = 0; while (i < 64) : (i += 1) { flags[i] = 0; }
    i = 0; while (i < n) : (i += step) { flags[i] = 1; }
    var c: u32 = 0; i = 0; while (i < 64) : (i += 1) { c += flags[i]; }
    return c;
}
