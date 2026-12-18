// @export sum(ptr:96,u24)
// @export fillInc(ptr:96,u24,i32)
// @export peek16(ptr:16,u7)
// @export swapBytes(ptr:8)
export function sum(p: usize, n: i32): i32 { let s = 0; for (let i = 0; i < n; i++) s += load<i32>(p + (<usize>i << 2)); return s; }
export function fillInc(p: usize, n: i32, v: i32): void { for (let i = 0; i < n; i++) store<i32>(p + (<usize>i << 2), v + i); }
export function peek16(p: usize, i: i32): i32 { return <i32>load<i16>(p + <usize>i * 2) + <i32>load<u16>(p + <usize>i * 2); }
export function swapBytes(p: usize): void { const a = load<u8>(p); store<u8>(p, load<u8>(p, 3)); store<u8>(p, a, 3); }
