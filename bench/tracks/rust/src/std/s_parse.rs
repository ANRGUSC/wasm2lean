// parsing text in caller memory: integers, floats, radices, and the errors
unsafe fn text<'a>(p: *const u8) -> &'a str {
    let mut n = 0;
    while *p.add(n) != 0 { n += 1; }
    std::str::from_utf8(std::slice::from_raw_parts(p, n)).unwrap()
}

fn digits(seed: u32, n: u32) -> String {
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; char::from(b'0' + (s % 10) as u8) }).collect()
}

// @export parse_i32(i32,u12,u2)
#[no_mangle]
pub extern "C" fn parse_i32(seed: u32, n: u32, neg: u32) -> i32 {
    let s = format!("{}{}", if neg == 1 { "-" } else { "" }, digits(seed, n));
    match s.parse::<i32>() { Ok(v) => v, Err(_) => i32::MIN + s.len() as i32 }
}

// @export parse_u64(i32,u22)
#[no_mangle]
pub extern "C" fn parse_u64(seed: u32, n: u32) -> u64 { digits(seed, n).parse::<u64>().unwrap_or(n as u64) }

// @export parse_f64(i32,u8,u8)
#[no_mangle]
pub extern "C" fn parse_f64(seed: u32, a: u32, b: u32) -> f64 {
    format!("{}.{}", digits(seed, a + 1), digits(!seed, b + 1)).parse::<f64>().unwrap()
}

// @export parse_exp(i32,r:-30:30)
#[no_mangle]
pub extern "C" fn parse_exp(seed: u32, e: i32) -> f64 { format!("{}e{}", digits(seed, 5), e).parse::<f64>().unwrap() }

// @export from_radix(i32,r:2:36)
#[no_mangle]
pub extern "C" fn from_radix(v: u32, radix: u32) -> i64 {
    let s = format!("{:x}", v);
    match i64::from_str_radix(&s, radix) { Ok(x) => x, Err(_) => -1 }
}

// @export raw_text(str:10)
#[no_mangle]
pub unsafe extern "C" fn raw_text(p: *const u8) -> i32 {
    match text(p).trim().parse::<i32>() { Ok(v) => v, Err(e) => -(format!("{}", e).len() as i32) }
}

// @export parse_bool_char(str:6)
#[no_mangle]
pub unsafe extern "C" fn parse_bool_char(p: *const u8) -> u32 {
    let s = text(p);
    (s.parse::<bool>().is_ok() as u32) * 2 + s.parse::<char>().is_ok() as u32
}
