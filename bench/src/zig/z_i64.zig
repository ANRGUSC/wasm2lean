// @export mulhi(i64,i64)
// @export div_checked(i64,i64)
// @export add_ovf(i32,i32)
export fn mulhi(a: u64, b: u64) u64 {
    const al = a & 0xffffffff; const ah = a >> 32; const bl = b & 0xffffffff; const bh = b >> 32;
    const ll = al * bl; const lh = al * bh; const hl = ah * bl; const hh = ah * bh;
    const mid = (ll >> 32) + (lh & 0xffffffff) + (hl & 0xffffffff);
    return hh + (lh >> 32) + (hl >> 32) + (mid >> 32);
}
export fn div_checked(a: i64, b: i64) i64 { if (b == 0) return 0; if (a == -9223372036854775808 and b == -1) return a; return @divTrunc(a, b) +% @rem(a, b); }
export fn add_ovf(a: i32, b: i32) i32 { const r = @addWithOverflow(a, b); return if (r[1] != 0) -1 else r[0]; }
