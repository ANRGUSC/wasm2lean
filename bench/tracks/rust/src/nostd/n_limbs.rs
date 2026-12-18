// multi-word arithmetic on little-endian limbs in caller memory
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn limbs<'a>(p: *mut u32, n: usize) -> &'a mut [u32] { core::slice::from_raw_parts_mut(p, n) }

// @export add_limbs(ptr:32,ptr:32)
#[no_mangle]
pub unsafe extern "C" fn add_limbs(a: *mut u32, b: *mut u32) -> u32 {
    let (a, b) = (limbs(a, 8), limbs(b, 8));
    let mut carry = 0u64;
    for i in 0..8 {
        let s = a[i] as u64 + b[i] as u64 + carry;
        a[i] = s as u32;
        carry = s >> 32;
    }
    carry as u32
}

// @export mul_small(ptr:32,i32)
#[no_mangle]
pub unsafe extern "C" fn mul_small(a: *mut u32, k: u32) -> u32 {
    let mut carry = 0u64;
    for x in limbs(a, 8).iter_mut() {
        let p = *x as u64 * k as u64 + carry;
        *x = p as u32;
        carry = p >> 32;
    }
    carry as u32
}

// @export cmp_limbs(ptr:16,ptr:16)
#[no_mangle]
pub unsafe extern "C" fn cmp_limbs(a: *mut u32, b: *mut u32) -> i32 {
    let (a, b) = (limbs(a, 4), limbs(b, 4));
    for i in (0..4).rev() {
        if a[i] != b[i] { return if a[i] < b[i] { -1 } else { 1 }; }
    }
    0
}

// @export shl_limbs(ptr:32,u31)
#[no_mangle]
pub unsafe extern "C" fn shl_limbs(a: *mut u32, s: u32) -> u32 {
    let a = limbs(a, 8);
    if s == 0 { return 0; }
    let mut carry = 0u32;
    for x in a.iter_mut() {
        let next = *x >> (32 - s);
        *x = (*x << s) | carry;
        carry = next;
    }
    carry
}

// @export divrem_small(ptr:32,r:1:100000)
#[no_mangle]
pub unsafe extern "C" fn divrem_small(a: *mut u32, d: u32) -> u32 {
    let mut rem = 0u64;
    for x in limbs(a, 8).iter_mut().rev() {
        let cur = (rem << 32) | *x as u64;
        *x = (cur / d as u64) as u32;
        rem = cur % d as u64;
    }
    rem as u32
}

// @export bit_length(ptr:32)
#[no_mangle]
pub unsafe extern "C" fn bit_length(a: *mut u32) -> u32 {
    let a = limbs(a, 8);
    for i in (0..8).rev() { if a[i] != 0 { return i as u32 * 32 + 32 - a[i].leading_zeros(); } }
    0
}
