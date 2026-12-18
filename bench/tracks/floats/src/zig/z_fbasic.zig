// @export mix32(f32,f32)
// @export mix64(f64,f64)
// @export lerp(f64,f64,f64)
// @export avg3(f32,f32,f32)
export fn mix32(a: f32, b: f32) f32 { return (a + b) * (a - b) / (b + 1.5); }
export fn mix64(a: f64, b: f64) f64 { return a * b - a / (b * b + 1.0) + 0.25; }
export fn lerp(a: f64, b: f64, t: f64) f64 { return a + (b - a) * t; }
export fn avg3(a: f32, b: f32, c: f32) f32 { return (a + b + c) / 3.0; }
