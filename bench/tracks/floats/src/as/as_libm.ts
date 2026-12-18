// @export sin64(fr:-10:10)
// @export cos64(fr:-10:10)
// @export exp64(fr:-20:20)
// @export log64(fr:0:1000)
// @export pow64(fr:0:10,fr:-3:3)
// @export sqrt_f32(f32)
// @export atan2_64(fr:-5:5,fr:-5:5)
// @export round64(f64)
export function sin64(x: f64): f64 { return Math.sin(x); }
export function cos64(x: f64): f64 { return Math.cos(x); }
export function exp64(x: f64): f64 { return Math.exp(x); }
export function log64(x: f64): f64 { return Math.log(x); }
export function pow64(x: f64, y: f64): f64 { return Math.pow(x, y); }
export function sqrt_f32(x: f32): f32 { return Mathf.sqrt(x); }
export function atan2_64(y: f64, x: f64): f64 { return Math.atan2(y, x); }
export function round64(x: f64): f64 { return Math.round(x); }
