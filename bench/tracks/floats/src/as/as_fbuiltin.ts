// @export min64(f64,f64)
// @export max32(f32,f32)
// @export ceil64(f64)
// @export floor32(f32)
// @export trunc64(f64)
// @export nearest32(f32)
// @export copysign64(f64,f64)
// @export abs32(f32)
// @export sqrt32(f32)
export function min64(a: f64, b: f64): f64 { return min<f64>(a, b); }
export function max32(a: f32, b: f32): f32 { return max<f32>(a, b); }
export function ceil64(x: f64): f64 { return ceil<f64>(x); }
export function floor32(x: f32): f32 { return floor<f32>(x); }
export function trunc64(x: f64): f64 { return trunc<f64>(x); }
export function nearest32(x: f32): f32 { return nearest<f32>(x); }
export function copysign64(a: f64, b: f64): f64 { return copysign<f64>(a, b); }
export function abs32(x: f32): f32 { return abs<f32>(x); }
export function sqrt32(x: f32): f32 { return sqrt<f32>(x); }
