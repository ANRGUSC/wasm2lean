// Vec: growth, sorting, retain, dedup, drain; every call allocates and frees
fn gen(seed: u32, n: usize) -> Vec<i32> {
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; (s % 1000) as i32 - 500 }).collect()
}

// @export push_sum(i32,u200)
#[no_mangle]
pub extern "C" fn push_sum(seed: u32, n: u32) -> i64 {
    let mut v = Vec::new();
    for x in gen(seed, n as usize) { v.push(x as i64 * 3); }
    v.iter().sum()
}

// @export sorted_median(i32,u100)
#[no_mangle]
pub extern "C" fn sorted_median(seed: u32, n: u32) -> i32 {
    let mut v = gen(seed, n as usize);
    v.sort();
    if v.is_empty() { 0 } else { v[v.len() / 2] }
}

// @export dedup_len(i32,u150)
#[no_mangle]
pub extern "C" fn dedup_len(seed: u32, n: u32) -> u32 {
    let mut v: Vec<i32> = gen(seed, n as usize).into_iter().map(|x| x / 50).collect();
    v.sort_unstable();
    v.dedup();
    v.len() as u32
}

// @export retain_pos(i32,u150)
#[no_mangle]
pub extern "C" fn retain_pos(seed: u32, n: u32) -> i32 {
    let mut v = gen(seed, n as usize);
    v.retain(|&x| x > 0);
    v.iter().fold(0, |a, &b| a ^ b) + v.len() as i32
}

// @export drain_mid(i32,u60)
#[no_mangle]
pub extern "C" fn drain_mid(seed: u32, n: u32) -> i32 {
    let mut v = gen(seed, n as usize + 4);
    let d: Vec<i32> = v.drain(1..3).collect();
    v.insert(0, d[0] - d[1]);
    v[0] + v[v.len() - 1]
}

// @export index_panics(i32,u30,u40)
#[no_mangle]
pub extern "C" fn index_panics(seed: u32, n: u32, i: u32) -> i32 { gen(seed, n as usize)[i as usize] }

// @export capacity_steps(u300)
#[no_mangle]
pub extern "C" fn capacity_steps(n: u32) -> u32 {
    let mut v: Vec<u16> = Vec::new();
    let mut grows = 0;
    let mut cap = v.capacity();
    for i in 0..n { v.push(i as u16); if v.capacity() != cap { cap = v.capacity(); grows += 1; } }
    grows * 1000 + cap as u32
}
