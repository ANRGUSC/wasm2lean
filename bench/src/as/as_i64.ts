// @export splitmix(i64)
// @export divrem(i64,i64)
// @export shifts(i64,i32)
// @export narrow(i64)
export function splitmix(x: u64): u64 { x += 0x9e3779b97f4a7c15; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9; x = (x ^ (x >> 27)) * 0x94d049bb133111eb; return x ^ (x >> 31); }
export function divrem(a: i64, b: i64): i64 { return a / b + a % b; }
export function shifts(a: i64, s: i32): i64 { return (a << s) ^ (a >> s) ^ (a >>> s); }
export function narrow(a: i64): i32 { return <i32>a + <i32>(a >> 32) + <i8>a + <i16>a; }
