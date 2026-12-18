// explicit panics: assert, unreachable, slice patterns, expect
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export assert_small(u150)
#[no_mangle]
pub extern "C" fn assert_small(x: u32) -> u32 { assert!(x < 100, "too large"); x * 2 }

// @export expect_some(u12)
#[no_mangle]
pub extern "C" fn expect_some(i: u32) -> u32 {
    const T: [u32; 10] = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3];
    *T.get(i as usize).expect("index")
}

// @export unreachable_arm(u5)
#[no_mangle]
pub extern "C" fn unreachable_arm(x: u32) -> u32 {
    match x { 0 => 10, 1 => 20, 2 => 30, 3 => 40, _ => unreachable!() }
}

// @export never_panics(u5)
#[no_mangle]
pub extern "C" fn never_panics(x: u32) -> u32 {
    match x % 4 { 0 => 10, 1 => 20, 2 => 30, 3 => 40, _ => unreachable!() }
}

// @export debug_only(i32,i32)
#[no_mangle]
pub extern "C" fn debug_only(a: u32, b: u32) -> u32 {
    debug_assert!(a != b, "equal");
    a ^ b
}

// @export first_two(ptr:8,u8)
#[no_mangle]
pub unsafe extern "C" fn first_two(p: *const u8, n: usize) -> u32 {
    match core::slice::from_raw_parts(p, n) {
        [a, b, ..] => *a as u32 * 256 + *b as u32,
        [a] => *a as u32,
        [] => panic!("empty"),
    }
}

// @export array_from(ptr:8,u8)
#[no_mangle]
pub unsafe extern "C" fn array_from(p: *const u8, n: usize) -> u32 {
    let a: [u8; 4] = core::slice::from_raw_parts(p, n).try_into().unwrap_or([9, 9, 9, 9]);
    u32::from_be_bytes(a)
}

// @export sub_overflow(u10,u10)
#[no_mangle]
pub extern "C" fn sub_overflow(a: u32, b: u32) -> u32 { a - b }
