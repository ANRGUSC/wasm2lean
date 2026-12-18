// @export gcd(i32,i32)
// @export gcd_rec(u5000,u5000)
// @export lcm(u3000,u3000)
unsigned gcd(unsigned a, unsigned b) { while (b) { unsigned t = a % b; a = b; b = t; } return a; }
unsigned gcd_rec(unsigned a, unsigned b) { return b == 0 ? a : gcd_rec(b, a % b); }
unsigned lcm(unsigned a, unsigned b) { unsigned g = gcd(a, b); return g ? a / g * b : 0; }
