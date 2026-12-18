// @export mix32(f32,f32)
// @export mix64(f64,f64)
// @export hyp(f64,f64)
// @export avg3(f32,f32,f32)
export function mix32(a: f32, b: f32): f32 { return (a + b) * (a - b) / (b + 1.5); }
export function mix64(a: f64, b: f64): f64 { return a * b - a / (b * b + 1.0) + 0.25; }
export function hyp(a: f64, b: f64): f64 { return sqrt<f64>(a * a + b * b); }
export function avg3(a: f32, b: f32, c: f32): f32 { return (a + b + c) / 3.0; }
