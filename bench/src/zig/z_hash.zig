// @export fnv1a(ptr:48,u48)
// @export mix64(i64)
// @export rotl(i32,i32)
export fn fnv1a(p: [*]const u8, n: u32) u32 { var h: u32 = 2166136261; var i: u32 = 0; while (i < n) : (i += 1) { h ^= p[i]; h *%= 16777619; } return h; }
export fn mix64(x0: u64) u64 { var x = x0; x ^= x >> 33; x *%= 0xff51afd7ed558ccd; x ^= x >> 33; x *%= 0xc4ceb9fe1a85ec53; x ^= x >> 33; return x; }
export fn rotl(x: u32, r: u32) u32 { return (x << @truncate(r)) | (x >> @truncate(32 -% r)); }
