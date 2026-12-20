// bit manipulation: the intrinsics become clz/ctz/popcnt, the loops do not
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export popcount(i32)
#[no_mangle]
pub extern "C" fn popcount(x: u32) -> u32 { x.count_ones() }

// @export popcount_loop(i32)
#[no_mangle]
pub extern "C" fn popcount_loop(mut x: u32) -> u32 {
    let mut n = 0;
    while x != 0 { x &= x - 1; n += 1; }
    n
}

// @export leading(i64)
#[no_mangle]
pub extern "C" fn leading(x: u64) -> u32 { x.leading_zeros() + x.trailing_zeros() }

// @export reverse_bits32(i32)
#[no_mangle]
pub extern "C" fn reverse_bits32(x: u32) -> u32 { x.reverse_bits() ^ x.swap_bytes() }

// @export next_pow2(i32)
#[no_mangle]
pub extern "C" fn next_pow2(x: u32) -> u32 {
    match x.checked_next_power_of_two() { Some(p) => p, None => 0 }
}

// @export parity64(i64)
#[no_mangle]
pub extern "C" fn parity64(mut x: u64) -> u32 {
    x ^= x >> 32; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4;
    ((0x6996u64 >> (x & 15)) & 1) as u32
}

// @export bit_at(i64,u80)
#[no_mangle]
pub extern "C" fn bit_at(x: u64, i: u32) -> u32 {
    if i >= 64 { 2 } else { ((x >> i) & 1) as u32 }
}
