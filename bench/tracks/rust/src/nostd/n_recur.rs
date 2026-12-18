// recursion: depth depends on the argument
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

fn fib_rec(n: u32) -> u64 { if n < 2 { n as u64 } else { fib_rec(n - 1) + fib_rec(n - 2) } }

// @export fib(u18)
#[no_mangle]
pub extern "C" fn fib(n: u32) -> u64 { fib_rec(n) }

// @export fib_iter(u90)
#[no_mangle]
pub extern "C" fn fib_iter(n: u32) -> u64 {
    let (mut a, mut b) = (0u64, 1u64);
    for _ in 0..n { let t = a.wrapping_add(b); a = b; b = t; }
    a
}

fn ack(m: u32, n: u32) -> u32 {
    if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) }
}

// @export ackermann(u2,u3)
#[no_mangle]
pub extern "C" fn ackermann(m: u32, n: u32) -> u32 { ack(m, n) }

fn binom(n: u32, k: u32) -> u64 {
    if k == 0 || k == n { 1 } else { binom(n - 1, k - 1) + binom(n - 1, k) }
}

// @export binomial(u14,u7)
#[no_mangle]
pub extern "C" fn binomial(n: u32, k: u32) -> u64 { if k > n { 0 } else { binom(n, k) } }

fn hanoi(n: u32, moves: &mut u32) { if n > 0 { hanoi(n - 1, moves); *moves += 1; hanoi(n - 1, moves); } }

// @export hanoi_moves(u12)
#[no_mangle]
pub extern "C" fn hanoi_moves(n: u32) -> u32 { let mut m = 0; hanoi(n, &mut m); m }

fn is_even(n: u32) -> bool { if n == 0 { true } else { is_odd(n - 1) } }
fn is_odd(n: u32) -> bool { if n == 0 { false } else { is_even(n - 1) } }

// @export parity_mutual(u200)
#[no_mangle]
pub extern "C" fn parity_mutual(n: u32) -> u32 { is_even(n) as u32 }

fn digits(n: u64, base: u64) -> u32 { if n < base { 1 } else { 1 + digits(n / base, base) } }

// @export count_digits(i64,r:2:36)
#[no_mangle]
pub extern "C" fn count_digits(n: u64, base: u64) -> u32 { digits(n, base) }
