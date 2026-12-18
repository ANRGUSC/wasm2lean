// @export crc32(ptr:40,u40)
// @export adler(ptr:48,u48)
export function crc32(p: usize, n: i32): u32 { let c: u32 = 0xffffffff; for (let i = 0; i < n; i++) { c ^= load<u8>(p + <usize>i); for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & (0 - (c & 1))); } return ~c; }
export function adler(p: usize, n: i32): u32 { let a: u32 = 1, b: u32 = 0; for (let i = 0; i < n; i++) { a = (a + load<u8>(p + <usize>i)) % 65521; b = (b + a) % 65521; } return (b << 16) | a; }
