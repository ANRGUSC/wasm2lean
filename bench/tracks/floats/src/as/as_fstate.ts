// @export push(f64)
// @export mean()
// @export reset(f32)
// @export decay(fr:0:1)
let total: f64 = 0;
let count: i32 = 0;
let level: f32 = 1;
export function push(x: f64): f64 { total += x; count++; return total; }
export function mean(): f64 { return count == 0 ? 0 : total / <f64>count; }
export function reset(v: f32): f32 { let old = level; level = v; total = 0; count = 0; return old; }
export function decay(k: f32): f32 { level *= k; return level + <f32>total; }
