// @export dot(f64s:8,f64s:8,u8)
// @export scale(f32s:8,u8,fr:-3:3)
// @export norm(f32s:8,u8)
// @export maxidx(f64s:8,r:1:8)
export fn dot(a: [*]const f64, b: [*]const f64, n: u32) f64 { var s: f64 = 0; var i: u32 = 0; while (i < n) : (i += 1) s += a[i] * b[i]; return s; }
export fn scale(a: [*]f32, n: u32, k: f32) void { var i: u32 = 0; while (i < n) : (i += 1) a[i] *= k; }
export fn norm(a: [*]const f32, n: u32) f32 { var s: f32 = 0; var i: u32 = 0; while (i < n) : (i += 1) s += a[i] * a[i]; return @sqrt(s); }
export fn maxidx(a: [*]const f64, n: u32) u32 { var k: u32 = 0; var i: u32 = 1; while (i < n) : (i += 1) { if (a[i] > a[k]) k = i; } return k; }
