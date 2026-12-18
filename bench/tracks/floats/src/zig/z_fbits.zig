// @export bits32(f32)
// @export bits64(f64)
// @export from32(i32)
// @export exponent(f64)
// @export is_nan(f64)
// @export copysign32(f32,f32)
const std = @import("std");
export fn bits32(x: f32) u32 { return @bitCast(x); }
export fn bits64(x: f64) u64 { return @bitCast(x); }
export fn from32(u: u32) f32 { return @bitCast(u); }
export fn exponent(x: f64) i32 { const u: u64 = @bitCast(x); return @as(i32, @intCast((u >> 52) & 0x7ff)) - 1023; }
export fn is_nan(x: f64) bool { return x != x; }
export fn copysign32(a: f32, b: f32) f32 { return std.math.copysign(a, b); }
