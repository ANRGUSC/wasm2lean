// standard input by lines: number, sort, remove duplicates, longest line
use std::io::{self, BufRead, Write};

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "number".to_string());
    let stdin = io::stdin();
    let mut lines: Vec<String> = Vec::new();
    for l in stdin.lock().lines() {
        match l {
            Ok(s) => lines.push(s),
            Err(e) => { eprintln!("read error: {:?}", e.kind()); std::process::exit(1) }
        }
    }
    let out = io::stdout();
    let mut out = out.lock();
    match mode.as_str() {
        "number" => for (i, l) in lines.iter().enumerate() { writeln!(out, "{:>4}  {}", i + 1, l).unwrap(); },
        "sort" => { lines.sort(); for l in &lines { writeln!(out, "{}", l).unwrap(); } }
        "uniq" => { lines.sort_unstable(); lines.dedup(); writeln!(out, "{} distinct", lines.len()).unwrap(); for l in &lines { writeln!(out, "{}", l).unwrap(); } }
        "rev" => for l in lines.iter().rev() { writeln!(out, "{}", l.chars().rev().collect::<String>()).unwrap(); },
        "longest" => {
            let best = lines.iter().max_by_key(|l| l.chars().count()).expect("no lines on standard input");
            writeln!(out, "{} chars: {}", best.chars().count(), best).unwrap();
        }
        "sum" => {
            let total: i64 = lines.iter().map(|l| l.trim().parse::<i64>().unwrap()).sum();
            writeln!(out, "sum {}", total).unwrap();
        }
        _ => { eprintln!("usage: w_lines number|sort|uniq|rev|longest|sum"); std::process::exit(2) }
    }
    out.flush().unwrap();
}
