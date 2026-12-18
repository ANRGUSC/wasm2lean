// @build wasi
use std::io::Read;
#[link(wasm_import_module = "classify")]
extern "C" { fn note(c: u32) -> u32; fn seen(i: u32) -> u32; }
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    for a in std::env::args().skip(1) { text.push_str(&a); }
    let letters: u32 = text.bytes().map(|b| unsafe { note(b as u32) }).sum();
    let mut top: Vec<(u32, char)> = (0..26).map(|i| (unsafe { seen(i) }, (b'a' + i as u8) as char)).filter(|p| p.0 > 0).collect();
    top.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    println!("{} letters, {} distinct", letters, top.len());
    for (n, c) in top.iter().take(5) { println!("{c} {n}"); }
    if letters == 0 { eprintln!("no letters"); std::process::exit(3); }
}
