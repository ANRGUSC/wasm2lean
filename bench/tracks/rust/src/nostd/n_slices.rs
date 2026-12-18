// slices over caller memory: bounds checks, iterators, chunks
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] { core::slice::from_raw_parts(p, n) }

// @export sum_bytes(ptr:64,u64)
#[no_mangle]
pub unsafe extern "C" fn sum_bytes(p: *const u8, n: usize) -> u32 {
    bytes(p, n).iter().map(|&b| b as u32).sum()
}

// @export index_checked(ptr:16,u20)
#[no_mangle]
pub unsafe extern "C" fn index_checked(p: *const u8, i: usize) -> u32 {
    let s = bytes(p, 16);
    s[i] as u32
}

// @export get_or_zero(ptr:16,u40)
#[no_mangle]
pub unsafe extern "C" fn get_or_zero(p: *const u8, i: usize) -> u32 {
    bytes(p, 16).get(i).copied().unwrap_or(0) as u32
}

// @export max_pos(ptr:32)
#[no_mangle]
pub unsafe extern "C" fn max_pos(p: *const u8) -> u32 {
    let s = bytes(p, 32);
    let mut best = 0usize;
    for (i, &b) in s.iter().enumerate() { if b > s[best] { best = i; } }
    best as u32
}

// @export chunk_xor(ptr:64)
#[no_mangle]
pub unsafe extern "C" fn chunk_xor(p: *const u8) -> u32 {
    let mut acc = 0u32;
    for c in bytes(p, 64).chunks_exact(4) {
        acc ^= u32::from_le_bytes([c[0], c[1], c[2], c[3]]).rotate_left(acc & 7);
    }
    acc
}

// @export split_sum(ptr:40,u50)
#[no_mangle]
pub unsafe extern "C" fn split_sum(p: *const u8, mid: usize) -> i32 {
    let (a, b) = bytes(p, 40).split_at(mid);
    a.iter().map(|&x| x as i32).sum::<i32>() - b.iter().map(|&x| x as i32).sum::<i32>()
}

// @export count_eq(ptr:48,u8)
#[no_mangle]
pub unsafe extern "C" fn count_eq(p: *const u8, v: u32) -> u32 {
    bytes(p, 48).iter().filter(|&&b| b as u32 == v % 4).count() as u32
}
