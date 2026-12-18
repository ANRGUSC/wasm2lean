// @export fibRec(u17)
// @export gcd(u5000,u5000)
// @export ack(u2,u3)
export function fibRec(n: i32): i32 { return n < 2 ? n : fibRec(n - 1) + fibRec(n - 2); }
export function gcd(a: u32, b: u32): u32 { return b == 0 ? a : gcd(b, a % b); }
export function ack(m: u32, n: u32): u32 { if (m == 0) return n + 1; if (n == 0) return ack(m - 1, 1); return ack(m - 1, ack(m, n - 1)); }
