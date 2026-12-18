// floating point from core: conversions that saturate, comparisons, bit patterns
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export to_int_sat(f64)
#[no_mangle]
pub extern "C" fn to_int_sat(x: f64) -> i32 { x as i32 }

// @export to_u64_sat(f32)
#[no_mangle]
pub extern "C" fn to_u64_sat(x: f32) -> u64 { x as u64 }

// @export mix(f64,f64,fr:0:1)
#[no_mangle]
pub extern "C" fn mix(a: f64, b: f64, t: f64) -> f64 { a * (1.0 - t) + b * t }

// @export clamp01(f32)
#[no_mangle]
pub extern "C" fn clamp01(x: f32) -> f32 {
    if x.is_nan() { 0.0 } else if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x }
}

// @export classify(f64)
#[no_mangle]
pub extern "C" fn classify(x: f64) -> u32 {
    use core::num::FpCategory::*;
    match x.classify() { Nan => 0, Infinite => 1, Zero => 2, Subnormal => 3, Normal => 4 }
}

// @export bits_roundtrip(i64)
#[no_mangle]
pub extern "C" fn bits_roundtrip(b: u64) -> u64 {
    let x = f64::from_bits(b);
    if x.is_nan() { 0 } else { (-x).to_bits() }
}

// @export total_order(f32,f32)
#[no_mangle]
pub extern "C" fn total_order(a: f32, b: f32) -> i32 {
    match a.total_cmp(&b) { core::cmp::Ordering::Less => -1, core::cmp::Ordering::Equal => 0, core::cmp::Ordering::Greater => 1 }
}

// @export poly(fr:-4:4)
#[no_mangle]
pub extern "C" fn poly(x: f64) -> f64 {
    let c = [1.0, -0.5, 0.25, -0.125, 0.0625];
    c.iter().rev().fold(0.0, |acc, &k| acc * x + k)
}
