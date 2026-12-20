// iterator chains that allocate: collect, group, flatten, peekable, windows
fn gen(seed: u32, n: u32) -> Vec<u32> {
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; s % 50 }).collect()
}

// @export run_lengths(i32,u80)
#[no_mangle]
pub extern "C" fn run_lengths(seed: u32, n: u32) -> u32 {
    let v: Vec<u32> = gen(seed, n).into_iter().map(|x| x / 20).collect();
    let mut runs: Vec<(u32, u32)> = Vec::new();
    let mut it = v.into_iter().peekable();
    while let Some(x) = it.next() {
        let mut len = 1;
        while it.peek() == Some(&x) { it.next(); len += 1; }
        runs.push((x, len));
    }
    runs.iter().fold(0u32, |a, &(x, l)| a.wrapping_mul(7).wrapping_add(x * 10 + l))
}

// @export partition_sums(i32,u100)
#[no_mangle]
pub extern "C" fn partition_sums(seed: u32, n: u32) -> u32 {
    let (even, odd): (Vec<u32>, Vec<u32>) = gen(seed, n).into_iter().partition(|x| x % 2 == 0);
    even.iter().sum::<u32>() * 1000 + odd.len() as u32
}

// @export flat_pairs(u12)
#[no_mangle]
pub extern "C" fn flat_pairs(n: u32) -> u32 {
    let pairs: Vec<(u32, u32)> = (0..n).flat_map(|a| (a..n).map(move |b| (a, b))).filter(|(a, b)| (a + b) % 3 == 0).collect();
    pairs.len() as u32 * 100 + pairs.last().map(|p| p.0 + p.1).unwrap_or(0)
}

// @export window_max(i32,u60)
#[no_mangle]
pub extern "C" fn window_max(seed: u32, n: u32) -> u32 {
    gen(seed, n).windows(3).map(|w| w[0] + w[1] + w[2]).max().unwrap_or(0)
}

// @export cumulative(i32,u60)
#[no_mangle]
pub extern "C" fn cumulative(seed: u32, n: u32) -> u32 {
    let sums: Vec<u32> = gen(seed, n).iter().scan(0u32, |s, &x| { *s += x; Some(*s) }).collect();
    sums.iter().rev().step_by(3).fold(0u32, |a, &b| a ^ b.rotate_left(3))
}

// @export chunked(i32,u50,r:1:7)
#[no_mangle]
pub extern "C" fn chunked(seed: u32, n: u32, k: u32) -> u32 {
    gen(seed, n).chunks(k as usize).map(|c| c.iter().product::<u32>() % 1000).sum()
}

// @export sorted_unique(i32,u90)
#[no_mangle]
pub extern "C" fn sorted_unique(seed: u32, n: u32) -> u32 {
    let mut v = gen(seed, n);
    v.sort_unstable_by(|a, b| b.cmp(a));
    v.dedup();
    v.iter().take(5).fold(0u32, |a, &b| a * 50 + b)
}

// @export zip_unzip(i32,u40)
#[no_mangle]
pub extern "C" fn zip_unzip(seed: u32, n: u32) -> u32 {
    let (a, b): (Vec<u32>, Vec<u32>) = gen(seed, n).into_iter().zip(gen(!seed, n)).map(|(x, y)| (x.max(y), x.min(y))).unzip();
    a.iter().sum::<u32>() - b.iter().sum::<u32>()
}
