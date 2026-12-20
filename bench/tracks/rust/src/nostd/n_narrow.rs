// 8- and 16-bit integers: sign extension, truncation, wrapping types
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
use core::num::Wrapping;

// @export sext8(i32)
#[no_mangle]
pub extern "C" fn sext8(x: i32) -> i32 { x as i8 as i32 }

// @export sext16_64(i64)
#[no_mangle]
pub extern "C" fn sext16_64(x: i64) -> i64 { (x as i16 as i64) ^ (x as i32 as i64) }

// @export add_u8(i32,i32)
#[no_mangle]
pub extern "C" fn add_u8(a: u32, b: u32) -> u32 { (a as u8).wrapping_add(b as u8) as u32 }

// @export checked_u8(u300,u300)
#[no_mangle]
pub extern "C" fn checked_u8(a: u32, b: u32) -> i32 {
    match (u8::try_from(a), u8::try_from(b)) {
        (Ok(x), Ok(y)) => match x.checked_mul(y) { Some(p) => p as i32, None => -1 },
        _ => -2,
    }
}

// @export wrapping_poly(i32)
#[no_mangle]
pub extern "C" fn wrapping_poly(x: i32) -> i32 {
    let w = Wrapping(x as i16);
    (w * w * w + Wrapping(3) * w - Wrapping(7)).0 as i32
}

// @export sat_i16(i32,i32)
#[no_mangle]
pub extern "C" fn sat_i16(a: i32, b: i32) -> i32 { (a as i16).saturating_add(b as i16) as i32 }

// @export avg_u16(i32,i32)
#[no_mangle]
pub extern "C" fn avg_u16(a: u32, b: u32) -> u32 { ((a as u16 as u32 + b as u16 as u32) / 2) as u16 as u32 }

// @export bool_mix(i32,i32)
#[no_mangle]
pub extern "C" fn bool_mix(a: i32, b: i32) -> u32 {
    let (p, q) = (a > 0, b % 3 == 0);
    (p && q) as u32 | ((p || q) as u32) << 1 | ((p ^ q) as u32) << 2 | ((!p) as u32) << 3
}
