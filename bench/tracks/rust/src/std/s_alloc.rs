// the allocator at work: many small blocks, growth of the memory, reuse after free
use std::arch::wasm32::memory_size;

// @export many_boxes(u400)
#[no_mangle]
pub extern "C" fn many_boxes(n: u32) -> u64 {
    let v: Vec<Box<u64>> = (0..n as u64).map(|i| Box::new(i * i)).collect();
    v.iter().map(|b| **b).sum()
}

// @export grow_pages(u6)
#[no_mangle]
pub extern "C" fn grow_pages(n: u32) -> u32 {
    let before = memory_size(0);
    let big = vec![7u8; n as usize * 70_000];
    let after = memory_size(0);
    (after - before) as u32 * 1000 + big.iter().step_by(4099).map(|&b| b as u32).sum::<u32>()
}

// @export reuse(u200,u200)
#[no_mangle]
pub extern "C" fn reuse(a: u32, b: u32) -> u32 {
    let first = vec![1u32; a as usize + 1];
    let addr1 = first.as_ptr() as usize;
    drop(first);
    let second = vec![2u32; b as usize + 1];
    let addr2 = second.as_ptr() as usize;
    (addr1 == addr2) as u32 + second.len() as u32 * 2
}

// @export shrink(u300)
#[no_mangle]
pub extern "C" fn shrink(n: u32) -> u32 {
    let mut v: Vec<u32> = Vec::with_capacity(512);
    v.extend(0..n);
    v.shrink_to_fit();
    v.capacity() as u32 * 2 + (v.iter().sum::<u32>() & 1)
}

// @export nested(u40,u40)
#[no_mangle]
pub extern "C" fn nested(rows: u32, cols: u32) -> u32 {
    let grid: Vec<Vec<u32>> = (0..rows).map(|r| (0..cols).map(|c| r * 31 + c).collect()).collect();
    grid.iter().flatten().fold(0u32, |a, &b| a.wrapping_mul(33) ^ b)
}

// @export string_growth(u120)
#[no_mangle]
pub extern "C" fn string_growth(n: u32) -> u32 {
    let mut s = String::new();
    for i in 0..n { s.push(char::from(b'a' + (i % 26) as u8)); if i % 7 == 0 { s.insert(0, '#'); } }
    s.len() as u32 * 3 + s.capacity() as u32
}

// @export zero_sized(u50)
#[no_mangle]
pub extern "C" fn zero_sized(n: u32) -> u32 {
    let v: Vec<()> = (0..n).map(|_| ()).collect();
    let b: Box<[u8]> = vec![0u8; 0].into_boxed_slice();
    v.len() as u32 + b.len() as u32
}

// @export too_large(u3)
#[no_mangle]
pub extern "C" fn too_large(k: u32) -> u32 {
    // the last size cannot be allocated in a 32-bit address space: the allocation error handler aborts
    let sizes = [1usize << 10, 1 << 16, 1 << 20, usize::MAX / 2];
    let v: Vec<u8> = Vec::with_capacity(sizes[k as usize]);
    v.capacity() as u32
}
