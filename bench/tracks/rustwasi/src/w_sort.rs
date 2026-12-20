// sorting on the heap: the library's stable and unstable sorts, keys, searching, a merge of runs
#[derive(Clone, Debug, PartialEq)]
struct Rec { key: u32, tag: u16, name: String }

fn records(n: usize, seed: u32) -> Vec<Rec> {
    let mut s = seed;
    (0..n).map(|i| {
        s = s.wrapping_mul(1103515245).wrapping_add(12345);
        let key = (s >> 16) % 97;
        Rec { key, tag: i as u16, name: format!("r{:03}-{}", key, (b'a' + (s >> 9) as u8 % 26) as char) }
    }).collect()
}

fn merge(a: &[u32], b: &[u32]) -> Vec<u32> {
    let (mut i, mut j, mut out) = (0, 0, Vec::with_capacity(a.len() + b.len()));
    while i < a.len() && j < b.len() { if a[i] <= b[j] { out.push(a[i]); i += 1 } else { out.push(b[j]); j += 1 } }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(50);
    let seed: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3);
    let recs = records(n, seed);
    let mut stable = recs.clone();
    stable.sort_by_key(|r| r.key);
    let in_order = stable.windows(2).all(|w| w[0].key < w[1].key || (w[0].key == w[1].key && w[0].tag < w[1].tag));
    println!("{} records, stable sort keeps the order of equal keys: {}", n, in_order);
    let mut by_name = recs.clone();
    by_name.sort_unstable_by(|a, b| a.name.cmp(&b.name).then(b.tag.cmp(&a.tag)));
    println!("first by name: {:?}", by_name.first().map(|r| (&r.name, r.tag)));
    println!("last by name: {:?}", by_name.last().map(|r| (&r.name, r.tag)));
    let mut keys: Vec<u32> = recs.iter().map(|r| r.key).collect();
    keys.sort_unstable();
    let distinct = { let mut k = keys.clone(); k.dedup(); k.len() };
    println!("distinct keys {}", distinct);
    for probe in [0u32, 13, 50, 96, 200] {
        match keys.binary_search(&probe) {
            Ok(i) => println!("  {} found (index is a match: {})", probe, keys[i] == probe),
            Err(i) => println!("  {} absent, would go at {}", probe, i),
        }
    }
    let half = keys.len() / 2;
    let (mut lo, mut hi) = (keys[..half].to_vec(), keys[half..].to_vec());
    lo.reverse();
    lo.sort();
    hi.sort_by(|a, b| b.cmp(a));
    hi.reverse();
    println!("merge of halves equals the sorted whole: {}", merge(&lo, &hi) == keys);
    let median = keys[keys.len() / 2];
    println!("median {}", median);
    let cached = { let mut v = recs.clone(); v.sort_by_cached_key(|r| r.name.len() * 1000 + r.key as usize); v.iter().map(|r| r.tag as u32).fold(0u32, |a, t| a.wrapping_mul(31).wrapping_add(t)) };
    println!("cached-key order check {:08x}", cached);
}
