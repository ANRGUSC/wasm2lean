// @export find(ptr:16,u255)
// @export all_ascii(ptr:16)
// @export sel(ptr:16,ptr:16,u255)
const B = @Vector(16, u8);
export fn find(p: *const [16]u8, c: u8) i32 { const v: B = p.*; const m: u16 = @bitCast(v == @as(B, @splat(c))); return if (m == 0) -1 else @ctz(m); }
export fn all_ascii(p: *const [16]u8) u32 { const v: B = p.*; return @intFromBool(@reduce(.Or, v) < 0x80); }
export fn sel(p: *[16]u8, q: *const [16]u8, t: u8) void { const a: B = p.*; const b: B = q.*; p.* = @select(u8, a > @as(B, @splat(t)), a, b); }
