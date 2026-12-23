// @export mask(ptr:16,u255)
// @export pick(ptr:16,ptr:16)
export function mask(p: usize, c: i32): i32 { return i8x16.bitmask(i8x16.eq(v128.load(p), i8x16.splat(<i8>c))) + (v128.any_true(v128.load(p)) ? 65536 : 0); }
export function pick(p: usize, q: usize): i32 { const v = i8x16.swizzle(v128.load(p), v128.load(q)); return i8x16.extract_lane_u(v, 0) + 256 * i8x16.extract_lane_s(v, 9); }
