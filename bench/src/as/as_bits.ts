// @export bits(i32)
// @export rot(i32,i32)
// @export bits64(i64)
// @export sel(i32,i32)
export function bits(x: i32): i32 { return clz<i32>(x) * 10000 + ctz<i32>(x) * 100 + popcnt<i32>(x); }
export function rot(x: i32, r: i32): i32 { return rotl<i32>(x, r) ^ rotr<i32>(x, r + 3); }
export function bits64(x: i64): i64 { return clz<i64>(x) * 10000 + ctz<i64>(x) * 100 + popcnt<i64>(x); }
export function sel(a: i32, b: i32): i32 { return select<i32>(a, b, a > b) + min<i32>(a, b) - max<i32>(a, b); }
