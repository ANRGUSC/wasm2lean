// numeric code on f64 with std: square roots, powers, a small linear solver, statistics
fn gen(seed: u32, n: usize) -> Vec<f64> {
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; (s % 2001) as f64 / 100.0 - 10.0 }).collect()
}

// @export mean_var(i32,u60)
#[no_mangle]
pub extern "C" fn mean_var(seed: u32, n: u32) -> f64 {
    let v = gen(seed, n as usize + 1);
    let mean = v.iter().sum::<f64>() / v.len() as f64;
    let var = v.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / v.len() as f64;
    mean + var.sqrt()
}

// @export norm(i32,u40)
#[no_mangle]
pub extern "C" fn norm(seed: u32, n: u32) -> f64 { gen(seed, n as usize).iter().map(|x| x * x).sum::<f64>().sqrt() }

// @export solve2(i32)
#[no_mangle]
pub extern "C" fn solve2(seed: u32) -> f64 {
    let v = gen(seed, 6);
    let (a, b, c, d, e, f) = (v[0], v[1], v[2], v[3], v[4], v[5]);
    let det = a * d - b * c;
    if det.abs() < 1e-9 { return f64::NAN; }
    (e * d - b * f) / det + (a * f - e * c) / det
}

// @export gauss3(i32)
#[no_mangle]
pub extern "C" fn gauss3(seed: u32) -> f64 {
    let v = gen(seed, 12);
    let mut m: Vec<Vec<f64>> = v.chunks(4).map(|r| r.to_vec()).collect();
    for i in 0..3 {
        let p = (i..3).max_by(|&a, &b| m[a][i].abs().total_cmp(&m[b][i].abs())).unwrap();
        m.swap(i, p);
        if m[i][i] == 0.0 { return 0.0; }
        for r in i + 1..3 {
            let f = m[r][i] / m[i][i];
            for c in i..4 { let t = m[i][c]; m[r][c] -= f * t; }
        }
    }
    m[2][3] / m[2][2]
}

// @export powi_sum(fr:-2:2,u12)
#[no_mangle]
pub extern "C" fn powi_sum(x: f64, n: u32) -> f64 { (0..=n as i32).map(|k| x.powi(k)).sum() }

// @export rounding(f64)
#[no_mangle]
pub extern "C" fn rounding(x: f64) -> f64 { x.floor() + x.ceil() * 2.0 + x.trunc() * 4.0 + x.round() * 8.0 + x.fract() }

// @export minmax(i32,u30)
#[no_mangle]
pub extern "C" fn minmax(seed: u32, n: u32) -> f64 {
    let v = gen(seed, n as usize);
    let lo = v.iter().copied().fold(f64::INFINITY, f64::min);
    let hi = v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    hi - lo
}

// @export f32_mix(f32,f32)
#[no_mangle]
pub extern "C" fn f32_mix(a: f32, b: f32) -> f32 { (a.abs().sqrt() + b.mul_add(2.0, 1.0)).copysign(a) }
