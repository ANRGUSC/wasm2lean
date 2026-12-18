// @export add(i32,i32)
// @export mulmix(i32,i32)
// @export avg(i32,i32)
// @export wide(i32,i32)
export function add(a: i32, b: i32): i32 { return a + b; }
export function mulmix(a: u32, b: u32): u32 { return (a * b) ^ (a >> 3) ^ (b << 5); }
export function avg(a: u32, b: u32): u32 { return (a & b) + ((a ^ b) >> 1); }
export function wide(a: u32, b: u32): u64 { return <u64>a * <u64>b + 1; }
