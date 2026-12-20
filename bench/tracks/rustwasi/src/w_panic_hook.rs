// a panic hook of the program's own: it reports on standard output, and may end the program
// itself with an exit code before the abort
use std::panic;

fn risky(n: i32) -> i32 {
    if n < 0 { panic!("negative input {}", n) }
    let v: Vec<i32> = (0..n).collect();
    v[5] + v.iter().sum::<i32>()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("report");
    let n: i32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10);
    let exit_in_hook = mode == "exit";
    if mode != "default" {
        panic::set_hook(Box::new(move |info| {
            let msg = if let Some(s) = info.payload().downcast_ref::<&str>() { s.to_string() }
                      else if let Some(s) = info.payload().downcast_ref::<String>() { s.clone() }
                      else { "unknown payload".to_string() };
            let line = info.location().map(|l| l.line()).unwrap_or(0);
            println!("hook: {} (line known: {})", msg, line > 0);
            if exit_in_hook { std::process::exit(3) }
        }));
    }
    println!("mode {} n {}", mode, n);
    if mode == "take" {
        let _ = panic::take_hook();
        println!("hook removed");
    }
    println!("risky = {}", risky(n));
}
