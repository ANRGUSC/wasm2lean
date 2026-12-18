// @build shared
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

type F = extern "C" fn(u32) -> u32;
type P = extern "C" fn(u32) -> bool;
#[no_mangle]
pub extern "C" fn map_sum(f: F, n: u32) -> u32 { (0..n).fold(0u32, |s, i| s.wrapping_add(f(i))) }
#[no_mangle]
pub extern "C" fn count_if(p: P, n: u32) -> u32 { (0..n).filter(|&i| p(i)).count() as u32 }
#[no_mangle]
pub extern "C" fn iterate(f: F, mut x: u32, n: u32) -> u32 { for _ in 0..n { x = f(x); } x }
extern "C" fn triple(x: u32) -> u32 { x.wrapping_mul(3) }
/* a function of this crate handed out for the other one to call */
#[no_mangle]
pub extern "C" fn tripler() -> F { triple }
