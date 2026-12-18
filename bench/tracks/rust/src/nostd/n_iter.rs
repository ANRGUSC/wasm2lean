// iterator adapters over ranges: what the optimizer makes of them differs a lot between builds
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export sum_squares(u200)
#[no_mangle]
pub extern "C" fn sum_squares(n: u32) -> u64 { (1..=n as u64).map(|x| x * x).sum() }

// @export sum_even(u300)
#[no_mangle]
pub extern "C" fn sum_even(n: u32) -> u32 { (0..n).filter(|x| x % 2 == 0).sum() }

// @export step_sum(u200,r:1:9)
#[no_mangle]
pub extern "C" fn step_sum(n: u32, step: u32) -> u32 { (0..n).step_by(step as usize).fold(0, |a, b| a ^ b.wrapping_mul(2654435761)) }

// @export zip_dot(u30,i32)
#[no_mangle]
pub extern "C" fn zip_dot(n: u32, k: i32) -> i32 {
    (0..n as i32).zip((0..n as i32).rev()).map(|(a, b)| a.wrapping_mul(b).wrapping_add(k)).fold(0, i32::wrapping_add)
}

// @export take_while_lt(i32)
#[no_mangle]
pub extern "C" fn take_while_lt(limit: u32) -> u32 {
    (1u32..).map(|x| x * x).take_while(|&x| x < limit % 100_000).count() as u32
}

// @export find_first(u500,r:2:40)
#[no_mangle]
pub extern "C" fn find_first(start: u32, d: u32) -> u32 {
    (start..start + 100).find(|x| x % d == 0 && x % (d + 1) == 0).unwrap_or(0)
}

// @export any_all(i32)
#[no_mangle]
pub extern "C" fn any_all(x: u32) -> u32 {
    let bits = |i: u32| (x >> i) & 1 == 1;
    ((0..32).any(bits) as u32) | (((0..8).all(bits) as u32) << 1) | (((0..32).filter(|&i| bits(i)).count() as u32) << 2)
}

// @export scan_max(i32,u20)
#[no_mangle]
pub extern "C" fn scan_max(seed: i32, n: u32) -> i32 {
    (0..n).scan(seed, |s, _| { *s = s.wrapping_mul(1103515245).wrapping_add(12345); Some(*s >> 16) }).max().unwrap_or(-1)
}
