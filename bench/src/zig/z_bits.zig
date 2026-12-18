// @export popc(i32)
// @export lead(i32)
// @export trail(i32)
// @export rev(i32)
// @export swap(i32)
export fn popc(x: u32) u32 { return @popCount(x); }
export fn lead(x: u32) u32 { return @clz(x); }
export fn trail(x: u32) u32 { return @ctz(x); }
export fn rev(x: u32) u32 { return @bitReverse(x); }
export fn swap(x: u32) u32 { return @byteSwap(x); }
