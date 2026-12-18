// the ways a Rust program stops: each export panics for some arguments and returns for others
use std::cell::RefCell;

// @export unwrap_none(u6)
#[no_mangle]
pub extern "C" fn unwrap_none(x: u32) -> u32 {
    let v: Vec<u32> = (0..4).collect();
    v.iter().copied().find(|&e| e == x).unwrap() + 1
}

// @export expect_err(u300)
#[no_mangle]
pub extern "C" fn expect_err(x: u32) -> u32 {
    let r: Result<u8, _> = u8::try_from(x);
    r.expect("does not fit in a byte") as u32
}

// @export explicit(u9,i32)
#[no_mangle]
pub extern "C" fn explicit(code: u32, v: i32) -> i32 {
    if code == 7 { panic!("code {} with value {}", code, v); }
    v.wrapping_mul(code as i32)
}

// @export double_borrow(u3)
#[no_mangle]
pub extern "C" fn double_borrow(x: u32) -> u32 {
    let cell = RefCell::new(vec![1u32, 2, 3]);
    let first = cell.borrow();
    if x == 2 { cell.borrow_mut().push(4); }
    first[0] + x
}

// @export overflow_add(i32,i32)
#[no_mangle]
pub extern "C" fn overflow_add(a: i32, b: i32) -> i32 { a + b }

// @export div_zero(i32,u3)
#[no_mangle]
pub extern "C" fn div_zero(a: i32, b: i32) -> i32 { a / b }

// @export slice_range(u12,u12)
#[no_mangle]
pub extern "C" fn slice_range(lo: u32, hi: u32) -> u32 {
    let data = [5u32, 4, 3, 2, 1, 0, 9, 8];
    data[lo as usize..hi as usize].iter().sum()
}

// @export assert_eq_fails(u4,u4)
#[no_mangle]
pub extern "C" fn assert_eq_fails(a: u32, b: u32) -> u32 {
    assert_eq!(a / 2, b / 2, "halves differ");
    a + b
}

// @export string_index(u12)
#[no_mangle]
pub extern "C" fn string_index(i: u32) -> u32 {
    let s = String::from("naïve café");
    s.as_bytes()[i as usize] as u32 + s[..i as usize].len() as u32
}

// @export never(u3)
#[no_mangle]
pub extern "C" fn never(x: u32) -> u32 {
    let v = vec![10u32, 20, 30, 40];
    v[x as usize % v.len()]
}
