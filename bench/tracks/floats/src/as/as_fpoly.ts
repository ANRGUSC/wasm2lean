// @export horner(fr:-2:2)
// @export newton(fr:0:10000)
// @export exp_series(fr:-4:4)
// @export pow_int(fr:-2:2,u12)
export function horner(x: f64): f64 { return ((((0.5 * x - 1.25) * x + 3.0) * x - 0.125) * x + 7.0) * x - 2.5; }
export function newton(x: f64): f64 {
  if (x <= 0) return 0;
  let g: f64 = x > 1 ? x * 0.5 : 1;
  for (let i = 0; i < 40; i++) { let n = 0.5 * (g + x / g); if (n == g) break; g = n; }
  return g;
}
export function exp_series(x: f64): f64 { let s: f64 = 1, t: f64 = 1; for (let i = 1; i < 24; i++) { t *= x / <f64>i; s += t; } return s; }
export function pow_int(x: f64, n: u32): f64 { let r: f64 = 1; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return r; }
