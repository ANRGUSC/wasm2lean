// floating point on the heap: matrices as Vec<Vec<f64>>, Gaussian elimination, printing
fn matrix(n: usize, seed: u32) -> Vec<Vec<f64>> {
    let mut s = seed;
    (0..n).map(|i| (0..n).map(|j| {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223);
        let x = ((s >> 8) % 2001) as f64 / 100.0 - 10.0;
        if i == j { x + 25.0 } else { x }
    }).collect()).collect()
}

fn mul(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    (0..n).map(|i| (0..n).map(|j| (0..n).map(|k| a[i][k] * b[k][j]).sum()).collect()).collect()
}

fn determinant(mut a: Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut det = 1.0;
    for c in 0..n {
        let p = (c..n).max_by(|&x, &y| a[x][c].abs().partial_cmp(&a[y][c].abs()).unwrap()).unwrap();
        if a[p][c] == 0.0 { return 0.0 }
        if p != c { a.swap(p, c); det = -det; }
        det *= a[c][c];
        for r in c + 1..n {
            let f = a[r][c] / a[c][c];
            for k in c..n { a[r][k] -= f * a[c][k]; }
        }
    }
    det
}

fn solve(a: &[Vec<f64>], b: &[f64]) -> Option<Vec<f64>> {
    let n = a.len();
    let mut m: Vec<Vec<f64>> = a.iter().zip(b).map(|(row, &y)| { let mut r = row.clone(); r.push(y); r }).collect();
    for c in 0..n {
        let p = (c..n).max_by(|&x, &y| m[x][c].abs().partial_cmp(&m[y][c].abs()).unwrap())?;
        if m[p][c].abs() < 1e-12 { return None }
        m.swap(p, c);
        for r in 0..n {
            if r != c {
                let f = m[r][c] / m[c][c];
                for k in c..=n { m[r][k] -= f * m[c][k]; }
            }
        }
    }
    Some((0..n).map(|i| m[i][n] / m[i][i]).collect())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(3);
    let seed: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
    let a = matrix(n, seed);
    for row in &a { println!("{}", row.iter().map(|x| format!("{:8.2}", x)).collect::<Vec<_>>().join(" ")); }
    let sq = mul(&a, &a);
    let trace: f64 = (0..n).map(|i| sq[i][i]).sum();
    println!("trace of the square: {:.4}", trace);
    println!("determinant: {:.6e}", determinant(a.clone()));
    let b: Vec<f64> = (0..n).map(|i| i as f64 + 1.0).collect();
    match solve(&a, &b) {
        Some(x) => {
            println!("solution: {}", x.iter().map(|v| format!("{:.6}", v)).collect::<Vec<_>>().join(", "));
            let resid: f64 = a.iter().zip(&b).map(|(row, y)| (row.iter().zip(&x).map(|(p, q)| p * q).sum::<f64>() - y).abs()).fold(0.0, f64::max);
            println!("residual below 1e-9: {}", resid < 1e-9);
        }
        None => println!("singular"),
    }
    let singular = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
    println!("singular system: {:?}, determinant {}", solve(&singular, &[1.0, 2.0]), determinant(singular.clone()));
    println!("specials: {} {} {} {:?} {}", f64::NAN, f64::INFINITY, -0.0f64, 0.1 + 0.2, 1e21);
}
