// @build shared
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[link(wasm_import_module = "hash")]
extern "C" {
    fn fnv1a(p: *const u8, n: usize) -> u64;
    fn rot13(p: *mut u8, n: usize);
    fn histogram(p: *const u8, n: usize, out: *mut u32) -> u32;
}
static mut BUF: [u8; 256] = [0; 256];
static mut HIST: [u32; 16] = [0; 16];
#[allow(static_mut_refs)]
fn fill(n: usize, seed: u32) -> &'static mut [u8] {
    let b = unsafe { &mut BUF[..n.min(256)] };
    let mut x = seed;
    for c in b.iter_mut() { x = x.wrapping_mul(1103515245).wrapping_add(12345); *c = b' ' + ((x >> 16) % 95) as u8; }
    b
}
#[no_mangle]
pub extern "C" fn digest(n: u32, seed: u32) -> u64 { let b = fill(n as usize, seed); unsafe { fnv1a(b.as_ptr(), b.len()) } }
#[no_mangle]
pub extern "C" fn rot_twice(n: u32, seed: u32) -> u32 {
    let b = fill(n as usize, seed);
    let before = unsafe { fnv1a(b.as_ptr(), b.len()) };
    unsafe { rot13(b.as_mut_ptr(), b.len()) };
    let mid = unsafe { fnv1a(b.as_ptr(), b.len()) };
    unsafe { rot13(b.as_mut_ptr(), b.len()) };
    let after = unsafe { fnv1a(b.as_ptr(), b.len()) };
    (before == after) as u32 + 2 * (before != mid) as u32
}
#[no_mangle]
#[allow(static_mut_refs)]
pub extern "C" fn spread(n: u32, seed: u32) -> u32 {
    let b = fill(n as usize, seed);
    let k = unsafe { histogram(b.as_ptr(), b.len(), HIST.as_mut_ptr()) };
    k * 1000 + unsafe { HIST[5] }
}
