// @build shared
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

type F = extern "C" fn(u32) -> u32;
type P = extern "C" fn(u32) -> bool;
#[link(wasm_import_module = "iter")]
extern "C" {
    fn map_sum(f: F, n: u32) -> u32;
    fn count_if(p: P, n: u32) -> u32;
    fn iterate(f: F, x: u32, n: u32) -> u32;
    fn tripler() -> F;
}
extern "C" fn square(x: u32) -> u32 { x.wrapping_mul(x) }
extern "C" fn collatz(x: u32) -> u32 { if x % 2 == 0 { x / 2 } else { x.wrapping_mul(3).wrapping_add(1) } }
extern "C" fn popcount_odd(x: u32) -> bool { x.count_ones() % 2 == 1 }
/* calls back into the library while the library is calling this */
extern "C" fn nested(x: u32) -> u32 { unsafe { map_sum(square, x % 5) } }
#[no_mangle]
pub extern "C" fn squares(n: u32) -> u32 { unsafe { map_sum(square, n) } }
#[no_mangle]
pub extern "C" fn odd_parity(n: u32) -> u32 { unsafe { count_if(popcount_odd, n) } }
#[no_mangle]
pub extern "C" fn orbit(x: u32, n: u32) -> u32 { unsafe { iterate(collatz, x, n) } }
#[no_mangle]
pub extern "C" fn triples(n: u32) -> u32 { unsafe { map_sum(tripler(), n).wrapping_add(tripler()(n)) } }
#[no_mangle]
pub extern "C" fn reenter(n: u32) -> u32 { unsafe { map_sum(nested, n) } }
