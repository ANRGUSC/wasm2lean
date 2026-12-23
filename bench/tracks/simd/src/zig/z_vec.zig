// @export addv(ptr:16,ptr:16)
// @export dotv(small:16,small:16)
// @export maxv(ptr:16)
const V = @Vector(4, i32);
export fn addv(a: *V, b: *const V) void { a.* = a.* +% b.*; }
export fn dotv(a: *const V, b: *const V) i32 { return @reduce(.Add, a.* *% b.*); }
export fn maxv(a: *const V) i32 { return @reduce(.Max, a.*); }
