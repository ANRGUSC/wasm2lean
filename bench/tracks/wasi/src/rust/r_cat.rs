// cat: standard input to standard output
use std::io::{self, Read, Write};
fn main() {
    let mut buf = [0u8; 53];
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut inp = stdin.lock();
    let mut out = stdout.lock();
    let mut total = 0usize;
    loop {
        let n = inp.read(&mut buf).expect("read");
        if n == 0 { break; }
        out.write_all(&buf[..n]).expect("write");
        total += n;
    }
    out.flush().unwrap();
    eprintln!("{} bytes", total);
}
