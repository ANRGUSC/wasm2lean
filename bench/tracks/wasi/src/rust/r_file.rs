// files: write, read back, append, metadata, a missing file
use std::fs::{self, OpenOptions};
use std::io::Write;
fn main() -> std::io::Result<()> {
    fs::write("report.txt", "first line\nsecond line\n")?;
    let s = fs::read_to_string("report.txt")?;
    println!("read {} bytes, {} lines", s.len(), s.lines().count());
    let mut f = OpenOptions::new().append(true).open("report.txt")?;
    writeln!(f, "third line, appended")?;
    drop(f);
    let s = fs::read_to_string("report.txt")?;
    for (i, l) in s.lines().enumerate() {
        println!("{}: {}", i + 1, l);
    }
    let md = fs::metadata("report.txt")?;
    println!("metadata: {} bytes, is_file {}, is_dir {}", md.len(), md.is_file(), md.is_dir());
    match fs::read_to_string("no-such-file.txt") {
        Ok(_) => println!("unexpected"),
        Err(e) => println!("missing file: {:?}", e.kind()),
    }
    match fs::read_to_string("input.txt") {
        Ok(t) => println!("input.txt holds {:?}", t),
        Err(e) => println!("input.txt: {:?}", e.kind()),
    }
    Ok(())
}
