// @build own
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[link(wasm_import_module = "nt")]
extern "C" {
    fn gcd(a: u64, b: u64) -> u64;
    fn modpow(b: u64, e: u64, m: u64) -> u64;
    fn is_prime(n: u64) -> u32;
}
#[no_mangle]
pub extern "C" fn count_primes(lo: u64, n: u32) -> u32 { (0..n as u64).map(|i| unsafe { is_prime(lo + i) }).sum() }
#[no_mangle]
pub extern "C" fn totient(n: u32) -> u32 { (1..=n as u64).filter(|&k| unsafe { gcd(k, n as u64) } == 1).count() as u32 }
#[no_mangle]
pub extern "C" fn fermat(a: u64, p: u64) -> u64 { unsafe { modpow(a, p - 1, p) } }
#[no_mangle]
pub extern "C" fn next_prime(mut n: u64) -> u64 { loop { n += 1; if unsafe { is_prime(n) } == 1 { return n; } } }
