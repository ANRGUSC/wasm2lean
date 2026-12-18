// @export sumTo(u300)
// @export fact(u20)
// @export fib(u50)
// @export countDown(u200)
export function sumTo(n: i32): i32 { let s = 0; for (let i = 1; i <= n; i++) s += i; return s; }
export function fact(n: i32): i64 { let r: i64 = 1; for (let i = 2; i <= n; i++) r *= i; return r; }
export function fib(n: i32): u32 { let a: u32 = 0, b: u32 = 1; while (n-- > 0) { const t = a + b; a = b; b = t; } return a; }
export function countDown(n: u32): u32 { let c: u32 = 0; do { c += n & 3; } while (n-- != 0); return c; }
