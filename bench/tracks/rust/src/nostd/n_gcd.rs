// number theory with loops and recursion
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

// @export gcd(u30000,u3000)
#[no_mangle]
pub extern "C" fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

fn gcd_rec(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd_rec(b, a % b) } }

// @export gcd64(i64,i64)
#[no_mangle]
pub extern "C" fn gcd64(a: u64, b: u64) -> u64 { gcd_rec(a, b) }

// @export lcm(u3000,u200)
#[no_mangle]
pub extern "C" fn lcm(a: u32, b: u32) -> u32 {
    if a == 0 || b == 0 { return 0; }
    a / gcd(a, b) * b
}

// @export powmod(i32,i32,r:1:65535)
#[no_mangle]
pub extern "C" fn powmod(base: u32, mut e: u32, m: u32) -> u32 {
    let mut b = (base % m) as u64;
    let mut r: u64 = 1 % m as u64;
    while e > 0 {
        if e & 1 == 1 { r = r * b % m as u64; }
        b = b * b % m as u64;
        e >>= 1;
    }
    r as u32
}

// @export is_prime(u3000)
#[no_mangle]
pub extern "C" fn is_prime(n: u32) -> u32 {
    if n < 2 { return 0; }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 { return 0; }
        d += 1;
    }
    1
}

// @export isqrt(i32)
#[no_mangle]
pub extern "C" fn isqrt(n: u32) -> u32 {
    if n < 2 { return n; }
    let mut x = n as u64;
    let mut y = (x + 1) / 2;
    while y < x { x = y; y = (x + n as u64 / x) / 2; }
    x as u32
}
