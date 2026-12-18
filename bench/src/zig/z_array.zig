// @export sum(small:96,u24)
// @export max(ptr:96,r:1:24)
// @export reverse(ptr:96,u24)
export fn sum(p: [*]const i32, n: u32) i32 { var s: i32 = 0; var i: u32 = 0; while (i < n) : (i += 1) { s +%= p[i]; } return s; }
export fn max(p: [*]const i32, n: u32) i32 { var m: i32 = p[0]; var i: u32 = 1; while (i < n) : (i += 1) { if (p[i] > m) m = p[i]; } return m; }
export fn reverse(p: [*]i32, n: u32) void { if (n == 0) return; var i: u32 = 0; var j: u32 = n - 1; while (i < j) { const t = p[i]; p[i] = p[j]; p[j] = t; i += 1; j -= 1; } }
