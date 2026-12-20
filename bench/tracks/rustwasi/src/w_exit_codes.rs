// ways for main to end: ExitCode, process::exit from a nested call, an error returned from main
use std::error::Error;
use std::fmt;
use std::process::ExitCode;

#[derive(Debug)]
struct Refused { code: u8, why: String }
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "refused ({}): {}", self.code, self.why) }
}
impl Error for Refused {}

fn nested(depth: u32, code: i32) -> u32 {
    if depth == 0 { println!("exiting from the innermost call"); std::process::exit(code) }
    nested(depth - 1, code) + 1
}

fn check(n: i64) -> Result<i64, Box<dyn Error>> {
    if n > 100 { return Err(Box::new(Refused { code: 5, why: format!("{} is too large", n) })) }
    let half: i64 = format!("{}", n / 2).parse()?;
    let word: u8 = format!("{}", n * 3).parse()?;
    Ok(half + word as i64)
}

fn main() -> Result<ExitCode, Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    let how = args.get(1).map(String::as_str).unwrap_or("ok");
    let n: i64 = match args.get(2) { Some(s) => s.parse()?, None => 0 };
    println!("how {} n {}", how, n);
    match how {
        "ok" => Ok(ExitCode::SUCCESS),
        "failure" => Ok(ExitCode::FAILURE),
        "code" => Ok(ExitCode::from(n as u8)),
        "exit" => { let _guard = vec![1u8; 100]; std::process::exit(n as i32) }
        "nested" => { println!("{}", nested(20, n as i32)); Ok(ExitCode::SUCCESS) }
        "check" => { println!("check = {}", check(n)?); Ok(ExitCode::SUCCESS) }
        "refuse" => Err(Box::new(Refused { code: n as u8, why: "asked to".to_string() })),
        "abort" => std::process::abort(),
        _ => Err("unknown way to end".into()),
    }
}
