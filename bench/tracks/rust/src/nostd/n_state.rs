// mutable statics: a counter, a ring buffer and a generator that keep state between calls
#![no_std]
#![allow(static_mut_refs)]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

static mut COUNTER: u32 = 0;
static mut RING: [i32; 8] = [0; 8];
static mut HEAD: usize = 0;
static mut SEED: u64 = 0x2545_F491_4F6C_DD1D;

// @export bump(u20)
#[no_mangle]
pub extern "C" fn bump(by: u32) -> u32 {
    unsafe { COUNTER = COUNTER.wrapping_add(by); COUNTER }
}

// @export push(i32)
#[no_mangle]
pub extern "C" fn push(v: i32) -> i32 {
    unsafe {
        let old = RING[HEAD];
        RING[HEAD] = v;
        HEAD = (HEAD + 1) % RING.len();
        old
    }
}

// @export ring_sum(u3)
#[no_mangle]
pub extern "C" fn ring_sum(k: u32) -> i32 {
    unsafe {
        for i in 0..k as usize { RING[i] = (i as i32 + 1) * 3; }
        RING.iter().fold(0i32, |a, &b| a.wrapping_add(b))
    }
}

// @export next_random(u5)
#[no_mangle]
pub extern "C" fn next_random(steps: u32) -> u64 {
    unsafe {
        let mut x = SEED;
        for _ in 0..=steps { x ^= x << 13; x ^= x >> 7; x ^= x << 17; }
        SEED = x;
        x
    }
}

// @export ring_at(u10)
#[no_mangle]
pub extern "C" fn ring_at(i: u32) -> i32 { unsafe { RING[i as usize] } }
