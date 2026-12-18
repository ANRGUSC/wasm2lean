// @export add_wrap(i32,i32)
// @export mul_add(i32,i32,i32)
// @export abs_i32(i32)
// @export clampz(i32,r:-50:0,r:1:50)
export fn add_wrap(a: i32, b: i32) i32 { return a +% b; }
export fn mul_add(a: u32, b: u32, c: u32) u32 { return a *% b +% c; }
export fn abs_i32(x: i32) i32 { return if (x < 0) 0 -% x else x; }
export fn clampz(x: i32, lo: i32, hi: i32) i32 { if (x < lo) return lo; if (x > hi) return hi; return x; }
