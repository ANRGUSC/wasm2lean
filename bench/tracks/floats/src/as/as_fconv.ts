// @export d2i(f64)
// @export f2u(f32)
// @export d2l(f64)
// @export i2f(i32)
// @export ul2d(i64)
// @export demote(f64)
// @export promote(f32)
// @export bits(f64)
// @export frombits(i32)
export function d2i(x: f64): i32 { return <i32>x; }
export function f2u(x: f32): u32 { return <u32>x; }
export function d2l(x: f64): i64 { return <i64>x; }
export function i2f(x: i32): f32 { return <f32>x; }
export function ul2d(x: u64): f64 { return <f64>x; }
export function demote(x: f64): f32 { return <f32>x; }
export function promote(x: f32): f64 { return <f64>x; }
export function bits(x: f64): u64 { return reinterpret<u64>(x); }
export function frombits(x: u32): f32 { return reinterpret<f32>(x); }
