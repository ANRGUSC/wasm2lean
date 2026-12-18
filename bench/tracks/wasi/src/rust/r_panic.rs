// ways to stop: return, exit code, panic, an error from main
use std::process;
fn checked(n: i32) -> Result<i32, String> {
    if n % 7 == 0 { Err(format!("{} is a multiple of seven", n)) } else { Ok(n * 2) }
}
fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let how = args.get(1).map(|s| s.as_str()).unwrap_or("return");
    println!("stopping by {}", how);
    match how {
        "exit" => process::exit(args.get(2).and_then(|s| s.parse().ok()).unwrap_or(9)),
        "panic" => panic!("asked to panic"),
        "unwrap" => { let v: Option<u32> = None; println!("{}", v.unwrap()); }
        "index" => { let v = vec![1, 2, 3]; let i = args.len() + 5; println!("{}", v[i]); }
        "error" => { checked(14)?; }
        "ok" => { println!("checked(5) = {}", checked(5)?); }
        _ => {}
    }
    Ok(())
}
