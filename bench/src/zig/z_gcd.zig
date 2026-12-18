// @export gcd(i32,i32)
// @export gcd_rec(u5000,u5000)
export fn gcd(a0: u32, b0: u32) u32 { var a = a0; var b = b0; while (b != 0) { const t = a % b; a = b; b = t; } return a; }
export fn gcd_rec(a: u32, b: u32) u32 { return if (b == 0) a else gcd_rec(b, a % b); }
