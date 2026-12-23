// @export sum_blocks(ptr:128,u8)
// @export xor_blocks(ptr:64,u4,i32)
export fn sum_blocks(p: [*]const [4]u32, n: u32) u32 { var s: @Vector(4, u32) = @splat(0); var i: u32 = 0; while (i < n) : (i += 1) { const v: @Vector(4, u32) = p[i]; s +%= v; } return @reduce(.Add, s); }
export fn xor_blocks(p: [*][4]u32, n: u32, k: u32) void { var i: u32 = 0; while (i < n) : (i += 1) { const v: @Vector(4, u32) = p[i]; p[i] = v ^ @as(@Vector(4, u32), @splat(k)); } }
