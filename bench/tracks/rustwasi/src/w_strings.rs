// strings as UTF-8: characters and bytes, case, searching, slicing where it is not allowed
fn describe(s: &str) {
    println!("{:?}: {} bytes, {} chars, ascii {}", s, s.len(), s.chars().count(), s.is_ascii());
    println!("  upper {:?} lower {:?}", s.to_uppercase(), s.to_lowercase());
    println!("  reversed {:?}", s.chars().rev().collect::<String>());
    let widths: Vec<usize> = s.chars().map(char::len_utf8).collect();
    println!("  widths {:?}", widths);
    if let Some((i, c)) = s.char_indices().find(|(_, c)| !c.is_ascii()) { println!("  first non-ascii {:?} at byte {}", c, i); }
    let words: Vec<&str> = s.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()).collect();
    println!("  words {:?}", words);
    let caps: String = words.iter().map(|w| { let mut c = w.chars(); c.next().map(|f| f.to_uppercase().collect::<String>() + c.as_str()).unwrap_or_default() }).collect::<Vec<_>>().join(" ");
    println!("  title {:?}", caps);
    println!("  escaped {}", s.escape_unicode().take(24).collect::<String>());
    println!("  utf16 units {}", s.encode_utf16().count());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (cut, texts): (Option<usize>, &[String]) = match args.first().and_then(|a| a.strip_prefix("--cut=")) {
        Some(n) => (Some(n.parse().expect("--cut needs a number")), &args[1..]),
        None => (None, &args[..]),
    };
    if texts.is_empty() { describe("Grüße, 世界! naïve café"); }
    for t in texts {
        describe(t);
        if let Some(n) = cut {
            println!("  is_char_boundary({}) = {}", n, t.is_char_boundary(n));
            println!("  cut {:?} | {:?}", &t[..n], &t[n..]);
        }
    }
    let bytes = [0x66u8, 0x6f, 0x80, 0x6f, 0xe4, 0xb8];
    println!("lossy {:?}", String::from_utf8_lossy(&bytes));
    println!("strict {:?}", std::str::from_utf8(&bytes).map_err(|e| (e.valid_up_to(), e.error_len())));
}
