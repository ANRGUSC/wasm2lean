// @build own
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

static mut SEEN: [u32; 26] = [0; 26];
#[no_mangle]
pub extern "C" fn note(c: u32) -> u32 {
    let c = (c as u8).to_ascii_lowercase();
    if c.is_ascii_lowercase() { unsafe { SEEN[(c - b'a') as usize] += 1; } 1 } else { 0 }
}
#[no_mangle]
pub extern "C" fn seen(i: u32) -> u32 { unsafe { SEEN[i as usize % 26] } }
