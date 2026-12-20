// parsing and formatting numbers by hand in caller memory
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn text<'a>(p: *const u8) -> &'a [u8] {
    let mut n = 0;
    while *p.add(n) != 0 { n += 1; }
    core::slice::from_raw_parts(p, n)
}

// @export atoi(str:12)
#[no_mangle]
pub unsafe extern "C" fn atoi(p: *const u8) -> i32 {
    let s = text(p);
    let (neg, digits) = match s.first() { Some(b'-') => (true, &s[1..]), _ => (false, s) };
    let mut v: i32 = 0;
    for &c in digits {
        if !c.is_ascii_digit() { break; }
        v = v.wrapping_mul(10).wrapping_add((c - b'0') as i32);
    }
    if neg { v.wrapping_neg() } else { v }
}

// @export itoa_len(i32,ptr:16)
#[no_mangle]
pub unsafe extern "C" fn itoa_len(v: i32, out: *mut u8) -> u32 {
    let buf = core::slice::from_raw_parts_mut(out, 16);
    let mut n = v.unsigned_abs();
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 { break; }
    }
    if v < 0 { i -= 1; buf[i] = b'-'; }
    (buf.len() - i) as u32 * 256 + buf[i] as u32
}

// @export count_upper(str:40)
#[no_mangle]
pub unsafe extern "C" fn count_upper(p: *const u8) -> u32 {
    text(p).iter().filter(|c| c.is_ascii_uppercase()).count() as u32
}

// @export to_lower_sum(str:32)
#[no_mangle]
pub unsafe extern "C" fn to_lower_sum(p: *const u8) -> u32 {
    text(p).iter().map(|c| c.to_ascii_lowercase() as u32).sum()
}

// @export is_palindrome(str:10)
#[no_mangle]
pub unsafe extern "C" fn is_palindrome(p: *const u8) -> u32 {
    let s = text(p);
    s.iter().eq(s.iter().rev()) as u32
}

// @export find_byte(str:40,r:32:126)
#[no_mangle]
pub unsafe extern "C" fn find_byte(p: *const u8, c: u32) -> i32 {
    match text(p).iter().position(|&b| b as u32 == c) { Some(i) => i as i32, None => -1 }
}

// @export utf8_ok(ptr:12)
#[no_mangle]
pub unsafe extern "C" fn utf8_ok(p: *const u8) -> u32 {
    match core::str::from_utf8(core::slice::from_raw_parts(p, 12)) { Ok(s) => s.chars().count() as u32, Err(e) => 100 + e.valid_up_to() as u32 }
}
