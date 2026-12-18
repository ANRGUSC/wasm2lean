// text from caller memory: words, lines, counting, rebuilding
use std::collections::BTreeMap;

unsafe fn text<'a>(p: *const u8) -> &'a str {
    let mut n = 0;
    while *p.add(n) != 0 { n += 1; }
    std::str::from_utf8(std::slice::from_raw_parts(p, n)).unwrap()
}
fn hash(s: &str) -> u32 { s.bytes().fold(2166136261u32, |h, b| (h ^ b as u32).wrapping_mul(16777619)) }

// @export word_count(str:48)
#[no_mangle]
pub unsafe extern "C" fn word_count(p: *const u8) -> u32 { text(p).split_whitespace().count() as u32 }

// @export longest_word(str:48)
#[no_mangle]
pub unsafe extern "C" fn longest_word(p: *const u8) -> u32 {
    text(p).split(|c: char| !c.is_alphanumeric()).map(str::len).max().unwrap_or(0) as u32
}

// @export reverse_words(str:40)
#[no_mangle]
pub unsafe extern "C" fn reverse_words(p: *const u8) -> u32 {
    let words: Vec<&str> = text(p).split(' ').collect();
    hash(&words.into_iter().rev().collect::<Vec<_>>().join(" "))
}

// @export letter_freq(str:60)
#[no_mangle]
pub unsafe extern "C" fn letter_freq(p: *const u8) -> u32 {
    let mut m: BTreeMap<char, u32> = BTreeMap::new();
    for c in text(p).chars().filter(|c| c.is_ascii_alphabetic()) { *m.entry(c.to_ascii_lowercase()).or_insert(0) += 1; }
    m.iter().max_by_key(|(&c, &n)| (n, std::cmp::Reverse(c))).map(|(&c, &n)| c as u32 * 100 + n).unwrap_or(0)
}

// @export caesar(str:32,u25)
#[no_mangle]
pub unsafe extern "C" fn caesar(p: *const u8, k: u32) -> u32 {
    let out: String = text(p).chars().map(|c| {
        if c.is_ascii_lowercase() { (b'a' + (c as u8 - b'a' + k as u8) % 26) as char }
        else if c.is_ascii_uppercase() { (b'A' + (c as u8 - b'A' + k as u8) % 26) as char }
        else { c }
    }).collect();
    hash(&out)
}

// @export replace_count(str:40)
#[no_mangle]
pub unsafe extern "C" fn replace_count(p: *const u8) -> u32 {
    let s = text(p);
    let r = s.replace("a", "<a>").replace(' ', "");
    (r.len() * 100 + s.matches('e').count()) as u32
}

// @export starts_ends(str:12,str:3)
#[no_mangle]
pub unsafe extern "C" fn starts_ends(p: *const u8, q: *const u8) -> u32 {
    let (s, t) = (text(p), text(q));
    s.starts_with(t) as u32 + 2 * s.ends_with(t) as u32 + 4 * s.contains(t) as u32
}
