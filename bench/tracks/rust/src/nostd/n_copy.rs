// bulk memory through safe slice methods: copy_from_slice, fill, rotate, copy_within
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn bytes<'a>(p: *mut u8, n: usize) -> &'a mut [u8] { core::slice::from_raw_parts_mut(p, n) }
fn sum(s: &[u8]) -> u32 { s.iter().fold(0u32, |a, &b| a.wrapping_mul(31).wrapping_add(b as u32)) }

// @export copy_half(ptr:64)
#[no_mangle]
pub unsafe extern "C" fn copy_half(p: *mut u8) -> u32 {
    let s = bytes(p, 64);
    let (a, b) = s.split_at_mut(32);
    a.copy_from_slice(b);
    sum(s)
}

// @export fill_range(ptr:64,u64,u64,i32)
#[no_mangle]
pub unsafe extern "C" fn fill_range(p: *mut u8, lo: usize, hi: usize, v: u32) -> u32 {
    let s = bytes(p, 64);
    if lo <= hi { s[lo..hi].fill(v as u8); }
    sum(s)
}

// @export rotate(ptr:48,u48)
#[no_mangle]
pub unsafe extern "C" fn rotate(p: *mut u8, k: usize) -> u32 {
    let s = bytes(p, 48);
    s.rotate_left(k);
    sum(s)
}

// @export overlap(ptr:64,u40)
#[no_mangle]
pub unsafe extern "C" fn overlap(p: *mut u8, k: usize) -> u32 {
    let s = bytes(p, 64);
    s.copy_within(0..24, k);
    sum(s)
}

// @export swap_halves(ptr:64)
#[no_mangle]
pub unsafe extern "C" fn swap_halves(p: *mut u8) -> u32 {
    let s = bytes(p, 64);
    let (a, b) = s.split_at_mut(32);
    a.swap_with_slice(b);
    sum(s)
}

// @export zero_big(ptr:256,u256)
#[no_mangle]
pub unsafe extern "C" fn zero_big(p: *mut u8, n: usize) -> u32 {
    let s = bytes(p, 256);
    s[..n].fill(0);
    let mut local = [0xAAu8; 128];
    local[..64].copy_from_slice(&s[64..128]);
    sum(&local) ^ sum(s)
}
