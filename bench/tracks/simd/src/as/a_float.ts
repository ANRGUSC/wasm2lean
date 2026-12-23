// @export scale(f32s:4,f32)
// @export len2(f64s:2)
export function scale(p: usize, k: f32): void { v128.store(p, f32x4.max(f32x4.mul(v128.load(p), f32x4.splat(k)), f32x4.splat(-1.5))); }
export function len2(p: usize): f64 { const v = v128.load(p); const s = f64x2.mul(v, v); return f64x2.extract_lane(s, 0) + f64x2.extract_lane(s, 1); }
