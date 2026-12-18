// @export newton_sqrt(fr:0:1000000)
// @export cbrt(fr:-1000:1000)
// @export exp_series(fr:-4:4)
// @export pow_int(fr:-2:2,u12)
export fn newton_sqrt(x: f64) f64 {
    if (x <= 0) return 0;
    var g: f64 = if (x > 1) x * 0.5 else 1;
    var i: u32 = 0;
    while (i < 40) : (i += 1) { const n = 0.5 * (g + x / g); if (n == g) break; g = n; }
    return g;
}
export fn cbrt(x: f64) f64 {
    if (x == 0) return 0;
    var g: f64 = if (x > 0) 1 else -1;
    var i: u32 = 0;
    while (i < 60) : (i += 1) g = g - (g * g * g - x) / (3.0 * g * g);
    return g;
}
export fn exp_series(x: f64) f64 { var s: f64 = 1; var t: f64 = 1; var i: u32 = 1; while (i < 24) : (i += 1) { t *= x / @as(f64, @floatFromInt(i)); s += t; } return s; }
export fn pow_int(x0: f64, n0: u32) f64 { var x = x0; var n = n0; var r: f64 = 1; while (n != 0) { if (n & 1 != 0) r *= x; x *= x; n >>= 1; } return r; }
