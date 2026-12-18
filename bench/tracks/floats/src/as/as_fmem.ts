// @export dot(f64s:8,f64s:8,u8)
// @export scale(f32s:8,u8,fr:-3:3)
// @export sum_sq(f32s:8,u8)
// @export prefix(f64s:8,u8)
export function dot(a: usize, b: usize, n: i32): f64 {
  let s: f64 = 0;
  for (let i = 0; i < n; i++) s += load<f64>(a + (<usize>i << 3)) * load<f64>(b + (<usize>i << 3));
  return s;
}
export function scale(a: usize, n: i32, k: f32): void {
  for (let i = 0; i < n; i++) store<f32>(a + (<usize>i << 2), load<f32>(a + (<usize>i << 2)) * k);
}
export function sum_sq(a: usize, n: i32): f32 {
  let s: f32 = 0;
  for (let i = 0; i < n; i++) { let v = load<f32>(a + (<usize>i << 2)); s += v * v; }
  return s;
}
export function prefix(a: usize, n: i32): f64 {
  let s: f64 = 0;
  for (let i = 0; i < n; i++) { s += load<f64>(a + (<usize>i << 3)); store<f64>(a + (<usize>i << 3), s); }
  return s;
}
