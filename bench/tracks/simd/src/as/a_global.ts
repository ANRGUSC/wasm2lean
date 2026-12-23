// @export feed(i32,i32)
// @export state()
let acc: v128 = i32x4(1, 2, 3, 4);
export function feed(a: i32, b: i32): i32 { acc = i32x4.mul(i32x4.add(acc, i32x4(a, b, a ^ b, 1)), i32x4.splat(31)); return i32x4.extract_lane(acc, 2) ^ i32x4.extract_lane(acc, 3); }
export function state(): i64 { return i64x2.extract_lane(acc, 0) + i64x2.extract_lane(acc, 1); }
