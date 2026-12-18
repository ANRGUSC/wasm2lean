// @export sum_to(u200)
// @export fact(u20)
// @export collatz(r:1:2000)
export fn sum_to(n: u32) u32 { var s: u32 = 0; var i: u32 = 0; while (i <= n) : (i += 1) { s +%= i; } return s; }
export fn fact(n: u32) u64 { var r: u64 = 1; var i: u64 = 2; while (i <= n) : (i += 1) { r *%= i; } return r; }
export fn collatz(start: u32) u32 { var n = start; var s: u32 = 0; while (n != 1) { n = if (n & 1 == 1) 3 *% n +% 1 else n >> 1; s += 1; } return s; }
