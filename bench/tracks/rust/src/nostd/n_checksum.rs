// checksums over caller memory: table-free CRC, Adler, FNV, a rolling hash
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] { core::slice::from_raw_parts(p, n) }

// @export crc32(ptr:48,u48)
#[no_mangle]
pub unsafe extern "C" fn crc32(p: *const u8, n: usize) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes(p, n) {
        crc ^= b as u32;
        for _ in 0..8 { crc = if crc & 1 != 0 { (crc >> 1) ^ 0xEDB8_8320 } else { crc >> 1 }; }
    }
    !crc
}

// @export adler32(ptr:64,u64)
#[no_mangle]
pub unsafe extern "C" fn adler32(p: *const u8, n: usize) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &x in bytes(p, n) { a = (a + x as u32) % 65521; b = (b + a) % 65521; }
    (b << 16) | a
}

// @export fnv1a64(ptr:40,u40)
#[no_mangle]
pub unsafe extern "C" fn fnv1a64(p: *const u8, n: usize) -> u64 {
    bytes(p, n).iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3))
}

// @export rolling(ptr:32,i32)
#[no_mangle]
pub unsafe extern "C" fn rolling(p: *const u8, base: u32) -> u32 {
    let mut h = 0u32;
    for w in bytes(p, 32).windows(4) {
        h = h.wrapping_mul(base | 1).wrapping_add(w[0] as u32 ^ ((w[3] as u32) << 8));
    }
    h
}

// @export fletcher16(ptr:24)
#[no_mangle]
pub unsafe extern "C" fn fletcher16(p: *const u8) -> u32 {
    let (mut s1, mut s2) = (0u16, 0u16);
    for &b in bytes(p, 24) { s1 = (s1 + b as u16) % 255; s2 = (s2 + s1) % 255; }
    ((s2 as u32) << 8) | s1 as u32
}
