// @build shared
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[no_mangle]
pub extern "C" fn fnv1a(p: *const u8, n: usize) -> u64 {
    let s = unsafe { core::slice::from_raw_parts(p, n) };
    s.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3))
}
#[no_mangle]
pub extern "C" fn rot13(p: *mut u8, n: usize) {
    for b in unsafe { core::slice::from_raw_parts_mut(p, n) } {
        *b = match *b { b'a'..=b'z' => (*b - b'a' + 13) % 26 + b'a', b'A'..=b'Z' => (*b - b'A' + 13) % 26 + b'A', c => c };
    }
}
#[no_mangle]
pub extern "C" fn histogram(p: *const u8, n: usize, out: *mut u32) -> u32 {
    let (s, h) = unsafe { (core::slice::from_raw_parts(p, n), core::slice::from_raw_parts_mut(out, 16)) };
    h.fill(0);
    for &b in s { h[(b >> 4) as usize] += 1; }
    h.iter().filter(|&&c| c != 0).count() as u32
}
