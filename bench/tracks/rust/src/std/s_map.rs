// ordered and hashed maps and sets
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn keys(seed: u32, n: u32, m: u32) -> impl Iterator<Item = u32> {
    let mut s = seed | 1;
    (0..n).map(move |_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; s % m })
}

// @export btree_count(i32,u200)
#[no_mangle]
pub extern "C" fn btree_count(seed: u32, n: u32) -> u32 {
    let mut m = BTreeMap::new();
    for k in keys(seed, n, 40) { *m.entry(k).or_insert(0u32) += 1; }
    m.iter().map(|(k, v)| k * v).sum::<u32>() + m.len() as u32
}

// @export btree_range(i32,u150,u40)
#[no_mangle]
pub extern "C" fn btree_range(seed: u32, n: u32, lo: u32) -> u32 {
    let s: BTreeSet<u32> = keys(seed, n, 64).collect();
    s.range(lo..lo + 10).fold(0, |a, &b| a * 3 + b)
}

// @export hash_count(i32,u200)
#[no_mangle]
pub extern "C" fn hash_count(seed: u32, n: u32) -> u32 {
    let mut m: HashMap<u32, u32> = HashMap::new();
    for k in keys(seed, n, 50) { *m.entry(k).or_default() += k; }
    let mut total = 0u32;
    for k in 0..50 { total = total.wrapping_mul(7).wrapping_add(m.get(&k).copied().unwrap_or(1)); }
    total
}

// @export hash_distinct(i32,u250)
#[no_mangle]
pub extern "C" fn hash_distinct(seed: u32, n: u32) -> u32 {
    keys(seed, n, 100).collect::<HashSet<_>>().len() as u32
}

// @export first_last(i32,u100)
#[no_mangle]
pub extern "C" fn first_last(seed: u32, n: u32) -> i32 {
    let m: BTreeMap<u32, u32> = keys(seed, n, 1000).enumerate().map(|(i, k)| (k, i as u32)).collect();
    match (m.first_key_value(), m.last_key_value()) {
        (Some((a, _)), Some((b, _))) => (*b - *a) as i32,
        _ => -1,
    }
}

// @export remove_evens(i32,u120)
#[no_mangle]
pub extern "C" fn remove_evens(seed: u32, n: u32) -> u32 {
    let mut m: BTreeMap<u32, ()> = keys(seed, n, 80).map(|k| (k, ())).collect();
    let before = m.len();
    m.retain(|k, _| k % 2 == 1);
    (before * 100 + m.len()) as u32
}

// @export missing_key(i32,u20,u30)
#[no_mangle]
pub extern "C" fn missing_key(seed: u32, n: u32, k: u32) -> u32 {
    let m: HashMap<u32, u32> = keys(seed, n, 30).map(|k| (k, k + 1)).collect();
    m[&k]
}
