// String: building, case, searching, splitting; UTF-8 handling from std
fn word(i: u32) -> &'static str {
    ["alpha", "Beta", "gamma", "DELTA", "épsilon", "zeta", "Eta", "θeta"][i as usize % 8]
}

fn hash(s: &str) -> u32 { s.bytes().fold(2166136261u32, |h, b| (h ^ b as u32).wrapping_mul(16777619)) }

// @export concat_hash(u7,u7,u7)
#[no_mangle]
pub extern "C" fn concat_hash(a: u32, b: u32, c: u32) -> u32 {
    let mut s = String::new();
    s.push_str(word(a));
    s.push('-');
    s += word(b);
    s.push_str(&word(c).to_uppercase());
    hash(&s) ^ s.len() as u32
}

// @export char_count(u7)
#[no_mangle]
pub extern "C" fn char_count(a: u32) -> u32 {
    let w = word(a);
    (w.chars().count() * 100 + w.len()) as u32
}

// @export repeat_len(u7,u20)
#[no_mangle]
pub extern "C" fn repeat_len(a: u32, n: u32) -> u32 { hash(&word(a).repeat(n as usize)) }

// @export find_sub(u7,u7)
#[no_mangle]
pub extern "C" fn find_sub(a: u32, b: u32) -> i32 {
    let hay = format!("{}{}{}", word(a), word(b), word(a));
    match hay.rfind(word(b)) { Some(i) => i as i32, None => -1 }
}

// @export split_join(i32)
#[no_mangle]
pub extern "C" fn split_join(mask: u32) -> u32 {
    let text: String = (0..8).filter(|i| mask >> i & 1 == 1).map(word).collect::<Vec<_>>().join(", ");
    let back: Vec<&str> = text.split(", ").collect();
    hash(&text) ^ back.len() as u32
}

// @export reverse_chars(u7)
#[no_mangle]
pub extern "C" fn reverse_chars(a: u32) -> u32 { hash(&word(a).chars().rev().collect::<String>()) }

// @export slice_boundary(u7,u9)
#[no_mangle]
pub extern "C" fn slice_boundary(a: u32, i: u32) -> u32 {
    // slicing in the middle of a character panics
    hash(&word(a)[i as usize..])
}

// @export trim_cmp(u7,u7)
#[no_mangle]
pub extern "C" fn trim_cmp(a: u32, b: u32) -> i32 {
    let x = format!("  {}\t", word(a));
    x.trim().to_lowercase().cmp(&word(b).to_lowercase()) as i32
}
