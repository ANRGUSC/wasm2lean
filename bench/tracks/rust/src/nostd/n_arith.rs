// integer arithmetic with the checks Rust puts in: overflow, division, shifts
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export add_checked(i32,i32)
#[no_mangle]
pub extern "C" fn add_checked(a: i32, b: i32) -> i32 {
    match a.checked_add(b) { Some(v) => v, None => i32::MAX }
}

// @export mul_wrapping(i32,i32)
#[no_mangle]
pub extern "C" fn mul_wrapping(a: i32, b: i32) -> i32 { a.wrapping_mul(b).wrapping_add(7) }

// @export div_or_trap(i32,i32)
#[no_mangle]
pub extern "C" fn div_or_trap(a: i32, b: i32) -> i32 { a / b }

// @export rem_euclid32(i32,r:1:1000)
#[no_mangle]
pub extern "C" fn rem_euclid32(a: i32, b: i32) -> i32 { a.rem_euclid(b) }

// @export sat_sub(i32,i32)
#[no_mangle]
pub extern "C" fn sat_sub(a: u32, b: u32) -> u32 { a.saturating_sub(b) }

// @export shift_mix(i32,u40)
#[no_mangle]
pub extern "C" fn shift_mix(a: i32, s: u32) -> i32 {
    let l = a.wrapping_shl(s);
    let r = a.wrapping_shr(s);
    l ^ r ^ (a.rotate_left(s & 31))
}

// @export abs_diff64(i64,i64)
#[no_mangle]
pub extern "C" fn abs_diff64(a: i64, b: i64) -> u64 { a.abs_diff(b) }

// @export add_plain(i32,i32)
#[no_mangle]
pub extern "C" fn add_plain(a: i32, b: i32) -> i32 { a + b }
