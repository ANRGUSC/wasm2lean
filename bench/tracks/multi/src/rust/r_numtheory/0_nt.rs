// @build own
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[no_mangle]
pub extern "C" fn gcd(mut a: u64, mut b: u64) -> u64 { while b != 0 { let t = a % b; a = b; b = t; } a }
#[no_mangle]
pub extern "C" fn modpow(mut b: u64, mut e: u64, m: u64) -> u64 {
    if m == 1 { return 0; }
    let mut r: u128 = 1;
    let mut bb = (b % m) as u128;
    while e > 0 { if e & 1 == 1 { r = r * bb % m as u128; } bb = bb * bb % m as u128; e >>= 1; }
    b = r as u64;
    b
}
#[no_mangle]
pub extern "C" fn is_prime(n: u64) -> u32 {
    if n < 2 { return 0; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] { if n % p == 0 { return (n == p) as u32; } }
    let (mut d, mut s) = (n - 1, 0);
    while d % 2 == 0 { d /= 2; s += 1; }
    'witness: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = modpow(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 0..s - 1 { x = (x as u128 * x as u128 % n as u128) as u64; if x == n - 1 { continue 'witness; } }
        return 0;
    }
    1
}
