// asking the allocator for room: capacities, reserve and shrink, requests that are refused
use std::collections::TryReserveError;

fn grow(n: usize) -> Result<usize, TryReserveError> {
    let mut v: Vec<u64> = Vec::new();
    v.try_reserve(n)?;
    Ok(v.capacity())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let how = args.get(1).map(String::as_str).unwrap_or("plain");
    let mut v: Vec<u32> = Vec::new();
    let mut changes = 0;
    let mut last = v.capacity();
    for i in 0..2000u32 {
        v.push(i);
        if v.capacity() != last { changes += 1; last = v.capacity(); }
    }
    println!("2000 pushes: capacity changed {} times, at least the length: {}", changes, v.capacity() >= v.len());
    v.truncate(10);
    v.shrink_to_fit();
    println!("after shrink: len {} capacity at least 10: {}", v.len(), v.capacity() >= 10);
    v.reserve_exact(90);
    println!("after reserve_exact: room for 100: {}", v.capacity() >= 100);
    let boxed: Box<[u32]> = v.into_boxed_slice();
    println!("boxed slice of {}", boxed.len());
    let mut s = String::with_capacity(8);
    for i in 0..300 { s.push_str(&i.to_string()); }
    println!("string of {} bytes", s.len());
    let leaked: &'static mut [u8] = Vec::leak(vec![7u8; 1000]);
    println!("leaked {} bytes, sum {}", leaked.len(), leaked.iter().map(|&b| b as u32).sum::<u32>());
    println!("try_reserve(1000): {:?}", grow(1000).map(|c| c >= 1000));
    println!("try_reserve(usize::MAX): {:?}", grow(usize::MAX).map_err(|e| e.to_string()));
    println!("try_reserve(usize::MAX / 8): {:?}", grow(usize::MAX / 8).map_err(|e| e.to_string()));
    match how {
        "overflow" => { let big: Vec<u64> = Vec::with_capacity(usize::MAX / 4); println!("{}", big.capacity()); }
        "reserve" => { let mut w = vec![1u16; 8]; w.reserve(usize::MAX - 4); println!("{}", w.capacity()); }
        "repeat" => { let t = "ab".repeat(usize::MAX / 2 + 1); println!("{}", t.len()); }
        "megabytes" => {
            let n: usize = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
            let blocks: Vec<Vec<u8>> = (0..n).map(|i| vec![i as u8; 1 << 20]).collect();
            println!("{} blocks of one megabyte, last bytes {:?}", blocks.len(), blocks.iter().map(|b| b[(1 << 20) - 1]).collect::<Vec<_>>());
        }
        _ => {}
    }
    println!("end");
}
