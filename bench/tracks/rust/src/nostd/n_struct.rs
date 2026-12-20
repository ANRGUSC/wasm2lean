// structs passed by pointer, returned through out-parameters, with padding and nested fields
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Vec2 { x: i32, y: i32 }

#[repr(C)]
pub struct Rect { min: Vec2, max: Vec2, tag: u8, weight: u64 }

// @export dot(small:8,small:8)
#[no_mangle]
pub unsafe extern "C" fn dot(a: *const Vec2, b: *const Vec2) -> i32 { (*a).x * (*b).x + (*a).y * (*b).y }

// @export area(small:32)
#[no_mangle]
pub unsafe extern "C" fn area(r: *const Rect) -> i64 {
    let r = &*r;
    (r.max.x - r.min.x) as i64 * (r.max.y - r.min.y) as i64
}

// @export normalize(small:32)
#[no_mangle]
pub unsafe extern "C" fn normalize(r: *mut Rect) -> i32 {
    let r = &mut *r;
    if r.min.x > r.max.x { core::mem::swap(&mut r.min.x, &mut r.max.x); }
    if r.min.y > r.max.y { core::mem::swap(&mut r.min.y, &mut r.max.y); }
    r.tag = 1;
    r.weight = (r.max.x - r.min.x) as u64;
    r.max.x - r.min.x + r.max.y - r.min.y
}

// @export midpoint(small:8,small:8,ptr:8)
#[no_mangle]
pub unsafe extern "C" fn midpoint(a: *const Vec2, b: *const Vec2, out: *mut Vec2) -> i32 {
    let m = Vec2 { x: ((*a).x + (*b).x) / 2, y: ((*a).y + (*b).y) / 2 };
    *out = m;
    m.x ^ m.y
}

fn make(i: i32) -> Rect {
    Rect { min: Vec2 { x: i, y: -i }, max: Vec2 { x: i * 2, y: i }, tag: (i & 7) as u8, weight: (i as u64) << 33 }
}

// @export by_value(u2000)
#[no_mangle]
pub extern "C" fn by_value(i: i32) -> u64 {
    let r = make(i);
    r.weight ^ r.tag as u64 ^ (r.max.x as u64)
}

// @export tuple_pair(i32,i32)
#[no_mangle]
pub extern "C" fn tuple_pair(a: i32, b: i32) -> i64 {
    fn divmod(a: i32, b: i32) -> (i32, i32) { if b == 0 { (0, a) } else { (a.wrapping_div(b), a.wrapping_rem(b)) } }
    let (q, r) = divmod(a, b);
    ((q as i64) << 32) | (r as u32 as i64)
}
