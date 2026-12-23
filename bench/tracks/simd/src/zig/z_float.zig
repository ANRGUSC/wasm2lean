// @export lerp(f32s:4,f32s:4,f32)
// @export sumf(f64s:4)
// @export sqrtv(f32s:4)
const F = @Vector(4, f32);
export fn lerp(a: *F, b: *const F, t: f32) void { a.* = a.* + (b.* - a.*) * @as(F, @splat(t)); }
export fn sumf(a: *const [4]f64) f64 { const x: @Vector(2, f64) = a[0..2].*; const y: @Vector(2, f64) = a[2..4].*; const s = x * y; return s[0] - s[1]; }
export fn sqrtv(a: *F) void { a.* = @sqrt(@abs(a.*)); }
