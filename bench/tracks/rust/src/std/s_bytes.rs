// byte buffers: hex and base64 by hand into Strings and Vecs, and back
fn gen(seed: u32, n: u32) -> Vec<u8> {
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; s as u8 }).collect()
}
fn hash(b: &[u8]) -> u32 { b.iter().fold(2166136261u32, |h, &x| (h ^ x as u32).wrapping_mul(16777619)) }

fn hex(data: &[u8]) -> String {
    const D: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(data.len() * 2);
    for &b in data { s.push(D[(b >> 4) as usize] as char); s.push(D[(b & 15) as usize] as char); }
    s
}
fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 { return None; }
    s.as_bytes().chunks(2).map(|p| Some((char::from(p[0]).to_digit(16)? * 16 + char::from(p[1]).to_digit(16)?) as u8)).collect()
}

// @export hex_roundtrip(i32,u40)
#[no_mangle]
pub extern "C" fn hex_roundtrip(seed: u32, n: u32) -> u32 {
    let data = gen(seed, n);
    let h = hex(&data);
    (unhex(&h).as_deref() == Some(&data[..])) as u32 + hash(h.as_bytes()) * 2
}

// @export unhex_bad(i32,u9)
#[no_mangle]
pub extern "C" fn unhex_bad(seed: u32, cut: u32) -> i32 {
    let mut h = hex(&gen(seed, 4));
    h.truncate(cut as usize);
    if seed & 1 == 1 { h.push('g'); }
    match unhex(&h) { Some(v) => v.len() as i32, None => -1 }
}

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
fn b64(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for c in data.chunks(3) {
        let n = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        out.push(B64[(n >> 18) as usize & 63]);
        out.push(B64[(n >> 12) as usize & 63]);
        out.push(if c.len() > 1 { B64[(n >> 6) as usize & 63] } else { b'=' });
        out.push(if c.len() > 2 { B64[n as usize & 63] } else { b'=' });
    }
    out
}

// @export base64_hash(i32,u50)
#[no_mangle]
pub extern "C" fn base64_hash(seed: u32, n: u32) -> u32 { let e = b64(&gen(seed, n)); hash(&e) ^ e.len() as u32 }

// @export extend_and_split(i32,u30,u30)
#[no_mangle]
pub extern "C" fn extend_and_split(seed: u32, a: u32, b: u32) -> u32 {
    let mut v = gen(seed, a);
    v.extend_from_slice(&gen(!seed, b));
    let tail = v.split_off(v.len() / 2);
    hash(&v).wrapping_sub(hash(&tail))
}

// @export le_words(i32,u9)
#[no_mangle]
pub extern "C" fn le_words(seed: u32, n: u32) -> u64 {
    let data = gen(seed, n * 8);
    data.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).fold(0, |a, b| a.rotate_left(5) ^ b)
}

// @export caller_bytes(ptr:40,u40)
#[no_mangle]
pub unsafe extern "C" fn caller_bytes(p: *const u8, n: usize) -> u32 {
    let owned = std::slice::from_raw_parts(p, n).to_vec();
    let mut sorted = owned.clone();
    sorted.sort_unstable();
    hash(&sorted) ^ hash(hex(&owned).as_bytes())
}
