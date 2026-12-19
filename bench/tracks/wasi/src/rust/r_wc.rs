// wc: lines, words, characters and bytes of standard input (UTF-8 aware)
use std::io::Read;
fn main() {
    let mut s = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut s) {
        eprintln!("wc: {}", e);
        std::process::exit(1);
    }
    let lines = s.lines().count();
    let words = s.split_whitespace().count();
    let chars = s.chars().count();
    println!("{:>6} lines {:>6} words {:>6} chars {:>6} bytes", lines, words, chars, s.len());
    if let Some(l) = s.lines().max_by_key(|l| l.chars().count()) {
        println!("longest line: {:?}", l);
    }
}
