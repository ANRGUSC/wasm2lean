// sort and deduplicate the lines of standard input; -n sorts numerically
use std::io::{self, BufRead, Write};
fn main() {
    let numeric = std::env::args().any(|a| a == "-n");
    let stdin = io::stdin();
    let mut lines: Vec<String> = stdin.lock().lines().map(|l| l.unwrap()).collect();
    let before = lines.len();
    if numeric {
        lines.sort_by(|a, b| {
            let x: i64 = a.trim().parse().unwrap_or(i64::MAX);
            let y: i64 = b.trim().parse().unwrap_or(i64::MAX);
            x.cmp(&y).then_with(|| a.cmp(b))
        });
    } else {
        lines.sort();
    }
    lines.dedup();
    let out = io::stdout();
    let mut out = out.lock();
    for l in &lines {
        writeln!(out, "{}", l).unwrap();
    }
    eprintln!("{} lines in, {} out", before, lines.len());
}
