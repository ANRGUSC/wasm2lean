// @export interleave(ptr:32)
// @export rot(ptr:16)
const V = @Vector(4, u32);
export fn interleave(p: *[8]u32) void { const a: V = p[0..4].*; const b: V = p[4..8].*; const lo = @shuffle(u32, a, b, [4]i32{ 0, -1, 1, -2 }); const hi = @shuffle(u32, a, b, [4]i32{ 2, -3, 3, -4 }); p[0..4].* = lo; p[4..8].* = hi; }
export fn rot(p: *[4]u32) void { const a: V = p.*; p.* = (a << @splat(7)) | (a >> @splat(25)); }
