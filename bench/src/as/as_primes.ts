// @export isPrime(u4000)
// @export countPrimes(u300)
// @export nthPrime(r:1:40)
export function isPrime(n: u32): bool { if (n < 2) return false; for (let d: u32 = 2; d * d <= n; d++) if (n % d == 0) return false; return true; }
export function countPrimes(n: u32): u32 { let c: u32 = 0; for (let i: u32 = 0; i < n; i++) if (isPrime(i)) c++; return c; }
export function nthPrime(k: u32): u32 { let n: u32 = 1; while (k > 0) { n++; if (isPrime(n)) k--; } return n; }
