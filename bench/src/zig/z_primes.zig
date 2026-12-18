// @export is_prime(u4000)
// @export count_primes(u300)
fn prime(n: u32) bool { if (n < 2) return false; var d: u32 = 2; while (d * d <= n) : (d += 1) { if (n % d == 0) return false; } return true; }
export fn is_prime(n: u32) u32 { return @intFromBool(prime(n)); }
export fn count_primes(n: u32) u32 { var c: u32 = 0; var i: u32 = 0; while (i < n) : (i += 1) { if (prime(i)) c += 1; } return c; }
