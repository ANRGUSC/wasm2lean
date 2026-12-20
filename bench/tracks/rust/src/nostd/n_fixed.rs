// fixed-point arithmetic in 64 and 128 bits (128-bit multiply and divide come from compiler-builtins)
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export mul_q32(i64,i64)
#[no_mangle]
pub extern "C" fn mul_q32(a: i64, b: i64) -> i64 { ((a as i128 * b as i128) >> 32) as i64 }

// @export mulhi(i64,i64)
#[no_mangle]
pub extern "C" fn mulhi(a: u64, b: u64) -> u64 { ((a as u128 * b as u128) >> 64) as u64 }

// @export div_q16(i32,i32)
#[no_mangle]
pub extern "C" fn div_q16(a: i32, b: i32) -> i32 {
    if b == 0 { return if a < 0 { i32::MIN } else { i32::MAX }; }
    let q = ((a as i64) << 16) / b as i64;
    q.clamp(i32::MIN as i64, i32::MAX as i64) as i32
}

// @export udiv128(i64,i64,i64)
#[no_mangle]
pub extern "C" fn udiv128(hi: u64, lo: u64, d: u64) -> u64 {
    let n = ((hi as u128) << 64) | lo as u128;
    if d == 0 { return u64::MAX; }
    (n / d as u128) as u64
}

// @export umod128(i64,i64,i64)
#[no_mangle]
pub extern "C" fn umod128(hi: u64, lo: u64, d: u64) -> u64 {
    let n = ((hi as u128) << 64) | lo as u128;
    (n % (d as u128 | 1)) as u64
}

// @export lerp_q8(i32,i32,u256)
#[no_mangle]
pub extern "C" fn lerp_q8(a: i32, b: i32, t: u32) -> i32 {
    let (a, b, t) = (a as i64, b as i64, t as i64);
    ((a * (256 - t) + b * t) >> 8) as i32
}

// @export checked_mul64(i64,i64)
#[no_mangle]
pub extern "C" fn checked_mul64(a: i64, b: i64) -> i64 {
    match a.checked_mul(b) { Some(v) => v, None => 0 }
}
