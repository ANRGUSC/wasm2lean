// @export sum(ptr:128,u32)
// @export addk(ptr:64,i32)
export function sum(p: usize, n: i32): i32 { let s = i32x4.splat(0); let i = 0; for (; i + 4 <= n; i += 4) s = i32x4.add(s, v128.load(p + (<usize>i << 2))); let r = i32x4.extract_lane(s, 0) + i32x4.extract_lane(s, 1) + i32x4.extract_lane(s, 2) + i32x4.extract_lane(s, 3); for (; i < n; i++) r += load<i32>(p + (<usize>i << 2)); return r; }
export function addk(p: usize, k: i32): void { const v = i32x4.splat(k); for (let i: usize = 0; i < 64; i += 16) v128.store(p + i, i32x4.add(v128.load(p + i), v)); }
