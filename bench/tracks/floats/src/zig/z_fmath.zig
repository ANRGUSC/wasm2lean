// @export sqrt64(f64)
// @export floor32(f32)
// @export ceil64(f64)
// @export trunc32(f32)
// @export abs64(f64)
// @export min64(f64,f64)
// @export max32(f32,f32)
// @export round64(f64)
export fn sqrt64(x: f64) f64 { return @sqrt(x); }
export fn floor32(x: f32) f32 { return @floor(x); }
export fn ceil64(x: f64) f64 { return @ceil(x); }
export fn trunc32(x: f32) f32 { return @trunc(x); }
export fn abs64(x: f64) f64 { return @abs(x); }
export fn min64(a: f64, b: f64) f64 { return @min(a, b); }
export fn max32(a: f32, b: f32) f32 { return @max(a, b); }
export fn round64(x: f64) f64 { return @round(x); }
