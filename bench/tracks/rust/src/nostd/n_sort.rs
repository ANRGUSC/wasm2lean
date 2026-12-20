// sorting in place in caller memory, without an allocator
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

unsafe fn words<'a>(p: *mut i32, n: usize) -> &'a mut [i32] { core::slice::from_raw_parts_mut(p, n) }

// @export insertion(small:64)
#[no_mangle]
pub unsafe extern "C" fn insertion(p: *mut i32) -> i32 {
    let a = words(p, 16);
    for i in 1..a.len() {
        let mut j = i;
        while j > 0 && a[j - 1] > a[j] { a.swap(j - 1, j); j -= 1; }
    }
    a[0] + a[15] * 3 + a[7]
}

// @export sort_unstable16(small:64)
#[no_mangle]
pub unsafe extern "C" fn sort_unstable16(p: *mut i32) -> i32 {
    let a = words(p, 16);
    a.sort_unstable();
    a[1] - a[14] + a[8]
}

// @export is_sorted(sorted:64)
#[no_mangle]
pub unsafe extern "C" fn is_sorted(p: *mut i32) -> u32 {
    words(p, 16).windows(2).all(|w| w[0] <= w[1]) as u32
}

// @export bsearch(sorted:64,r:-30:80)
#[no_mangle]
pub unsafe extern "C" fn bsearch(p: *mut i32, key: i32) -> i32 {
    match words(p, 16).binary_search(&key) { Ok(i) => i as i32, Err(i) => -(i as i32) - 1 }
}

// @export reverse_and_pick(small:64,u15)
#[no_mangle]
pub unsafe extern "C" fn reverse_and_pick(p: *mut i32, i: usize) -> i32 {
    let a = words(p, 16);
    a.reverse();
    a[i]
}

// @export select_min(small:64)
#[no_mangle]
pub unsafe extern "C" fn select_min(p: *mut i32) -> i32 {
    let a = words(p, 16);
    *a.iter().min().unwrap() - *a.iter().max().unwrap()
}
