// small matrices on the stack: nested loops over fixed arrays
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

type M3 = [[i32; 3]; 3];

fn make(seed: i32) -> M3 {
    let mut m = [[0; 3]; 3];
    let mut v = seed;
    for r in 0..3 { for c in 0..3 { v = v.wrapping_mul(31).wrapping_add(7); m[r][c] = v >> 20; } }
    m
}

fn mul(a: &M3, b: &M3) -> M3 {
    let mut out = [[0i32; 3]; 3];
    for i in 0..3 { for j in 0..3 { for k in 0..3 {
        out[i][j] = out[i][j].wrapping_add(a[i][k].wrapping_mul(b[k][j]));
    } } }
    out
}

// @export trace_product(i32,i32)
#[no_mangle]
pub extern "C" fn trace_product(s1: i32, s2: i32) -> i32 {
    let p = mul(&make(s1), &make(s2));
    p[0][0].wrapping_add(p[1][1]).wrapping_add(p[2][2])
}

// @export det3(i32)
#[no_mangle]
pub extern "C" fn det3(seed: i32) -> i64 {
    let m = make(seed);
    let g = |r: usize, c: usize| m[r][c] as i64;
    g(0, 0) * (g(1, 1) * g(2, 2) - g(1, 2) * g(2, 1)) - g(0, 1) * (g(1, 0) * g(2, 2) - g(1, 2) * g(2, 0))
        + g(0, 2) * (g(1, 0) * g(2, 1) - g(1, 1) * g(2, 0))
}

// @export transpose_at(i32,u4,u4)
#[no_mangle]
pub extern "C" fn transpose_at(seed: i32, r: u32, c: u32) -> i32 {
    let m = make(seed);
    let mut t = [[0; 3]; 3];
    for i in 0..3 { for j in 0..3 { t[j][i] = m[i][j]; } }
    t[r as usize][c as usize]
}

// @export row_max(i32,u2)
#[no_mangle]
pub extern "C" fn row_max(seed: i32, r: u32) -> i32 {
    *make(seed)[r as usize].iter().max().unwrap()
}

// @export power(i32,u6)
#[no_mangle]
pub extern "C" fn power(seed: i32, n: u32) -> i32 {
    let m = make(seed);
    let mut acc: M3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    for _ in 0..n { acc = mul(&acc, &m); }
    acc[0][2] ^ acc[2][0]
}
