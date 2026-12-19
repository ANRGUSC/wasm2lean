// time and randomness: only what must hold on every host is printed
use std::collections::HashMap;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
fn main() {
    let t0 = Instant::now();
    let mut x = 0u64;
    for i in 0..50_000u64 { x = x.wrapping_mul(6364136223846793005).wrapping_add(i); }
    let dt = t0.elapsed();
    println!("elapsed time is not negative: {}", dt >= Duration::from_nanos(0));
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    println!("after the year 2020: {}", now.as_secs() > 1_577_836_800);
    // HashMap takes its keys from the random source of the host
    let mut m: HashMap<u32, u32> = HashMap::new();
    for i in 0..100 { m.insert(i, i * i); }
    let mut total = 0u64;
    for (k, v) in &m { total += (*k as u64) * (*v as u64); }
    println!("hash map with {} entries, checksum {}", m.len(), total);
    println!("work checksum {:#x}", x);
}
