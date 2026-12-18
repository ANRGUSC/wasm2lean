// @export i2d(i32)
// @export u2f(i32)
// @export l2d(i64)
// @export demote(f64)
// @export promote(f32)
// @export d2i_sat(f64)
// @export f2u_sat(f32)
// @export d2l_checked(fr:-1000000:1000000)
const std = @import("std");
export fn i2d(x: i32) f64 { return @floatFromInt(x); }
export fn u2f(x: u32) f32 { return @floatFromInt(x); }
export fn l2d(x: i64) f64 { return @floatFromInt(x); }
export fn demote(x: f64) f32 { return @floatCast(x); }
export fn promote(x: f32) f64 { return x; }
export fn d2i_sat(x: f64) i32 { return std.math.lossyCast(i32, x); }
export fn f2u_sat(x: f32) u32 { return std.math.lossyCast(u32, x); }
export fn d2l_checked(x: f64) i64 { return @intFromFloat(x); }
