// enums, match, Option and Result without an allocator
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[derive(Clone, Copy, PartialEq)]
enum Shape { Circle(u32), Rect(u32, u32), Tri(u32, u32, u32), Empty }

fn decode(tag: u32, a: u32, b: u32) -> Shape {
    match tag % 4 {
        0 => Shape::Circle(a),
        1 => Shape::Rect(a, b),
        2 => Shape::Tri(a, b, a ^ b),
        _ => Shape::Empty,
    }
}

fn weight(s: Shape) -> u64 {
    match s {
        Shape::Circle(r) => 3 * r as u64 * r as u64,
        Shape::Rect(w, h) => w as u64 * h as u64,
        Shape::Tri(a, b, c) => (a as u64 + b as u64 + c as u64) / 2,
        Shape::Empty => 0,
    }
}

// @export shape_weight(u8,i32,i32)
#[no_mangle]
pub extern "C" fn shape_weight(tag: u32, a: u32, b: u32) -> u64 { weight(decode(tag, a, b)) }

fn checked_ratio(a: i32, b: i32) -> Option<i32> {
    if b == 0 { None } else { a.checked_div(b) }
}

// @export ratio_or(i32,i32,i32)
#[no_mangle]
pub extern "C" fn ratio_or(a: i32, b: i32, d: i32) -> i32 { checked_ratio(a, b).unwrap_or(d) }

fn parse_digit(c: u32) -> Result<u32, u32> {
    match c {
        48..=57 => Ok(c - 48),
        97..=102 => Ok(c - 87),
        65..=70 => Ok(c - 55),
        _ => Err(c),
    }
}

// @export hex_pair(r:40:110,r:40:110)
#[no_mangle]
pub extern "C" fn hex_pair(hi: u32, lo: u32) -> i32 {
    match (parse_digit(hi), parse_digit(lo)) {
        (Ok(h), Ok(l)) => (h * 16 + l) as i32,
        (Err(e), _) => -(e as i32),
        (_, Err(e)) => -(e as i32) - 1000,
    }
}

// @export same_shape(u8,u8,u3)
#[no_mangle]
pub extern "C" fn same_shape(t1: u32, t2: u32, a: u32) -> u32 {
    (decode(t1, a, a + 1) == decode(t2, a, a + 1)) as u32
}

// @export must_be_some(i32,i32)
#[no_mangle]
pub extern "C" fn must_be_some(a: i32, b: i32) -> i32 { checked_ratio(a, b).unwrap() }
