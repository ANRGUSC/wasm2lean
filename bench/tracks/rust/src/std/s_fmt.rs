// formatting: integers, padding, radices, floats; the results are hashed
fn hash(s: &str) -> u32 { s.bytes().fold(2166136261u32, |h, b| (h ^ b as u32).wrapping_mul(16777619)) }

// @export dec(i32)
#[no_mangle]
pub extern "C" fn dec(v: i32) -> u32 { let s = v.to_string(); hash(&s) ^ s.len() as u32 }

// @export padded(i32,u12)
#[no_mangle]
pub extern "C" fn padded(v: i32, w: u32) -> u32 { hash(&format!("[{:>width$}|{:<width$}|{:^+width$}]", v, v, v, width = w as usize)) }

// @export radices(i64)
#[no_mangle]
pub extern "C" fn radices(v: u64) -> u32 { hash(&format!("{:x} {:#X} {:o} {:#b}", v, v, v, v & 0xff)) }

// @export float_fixed(f64,u8)
#[no_mangle]
pub extern "C" fn float_fixed(x: f64, prec: u32) -> u32 { hash(&format!("{:.*}", prec as usize, x)) }

// @export float_shortest(f64)
#[no_mangle]
pub extern "C" fn float_shortest(x: f64) -> u32 { hash(&format!("{} {:e}", x, x)) }

// @export float32(f32)
#[no_mangle]
pub extern "C" fn float32(x: f32) -> u32 { hash(&format!("{:?}", x)) }

// @export debug_struct(i32,i32)
#[no_mangle]
pub extern "C" fn debug_struct(a: i32, b: i32) -> u32 {
    #[derive(Debug)]
    #[allow(dead_code)]
    struct P { x: i32, y: Option<i32>, tags: Vec<&'static str> }
    let p = P { x: a, y: if b % 2 == 0 { Some(b) } else { None }, tags: vec!["a", "b"] };
    hash(&format!("{:?}", p)) ^ hash(&format!("{:#?}", p))
}

// @export i128_dec(i64,i64)
#[no_mangle]
pub extern "C" fn i128_dec(hi: i64, lo: u64) -> u32 { hash(&(((hi as i128) << 64) | lo as i128).to_string()) }

// @export char_escape(u2000)
#[no_mangle]
pub extern "C" fn char_escape(c: u32) -> u32 {
    let ch = char::from_u32(c).unwrap_or('?');
    hash(&format!("{:?} {}", ch, ch.escape_unicode()))
}
