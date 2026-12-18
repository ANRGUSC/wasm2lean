// @export cmp_all(f64,f64)
// @export clamp(f32,fr:-5:0,fr:0:5)
// @export is_nan(f64)
// @export is_finite(f32)
// @export sign(f64)
export function cmp_all(a: f64, b: f64): i32 {
  return i32(a < b) | (i32(a <= b) << 1) | (i32(a > b) << 2) | (i32(a >= b) << 3) | (i32(a == b) << 4) | (i32(a != b) << 5);
}
export function clamp(x: f32, lo: f32, hi: f32): f32 { return x < lo ? lo : (x > hi ? hi : x); }
export function is_nan(x: f64): bool { return isNaN<f64>(x); }
export function is_finite(x: f32): bool { return isFinite<f32>(x); }
export function sign(x: f64): f64 { return x > 0 ? 1 : (x < 0 ? -1 : x); }
