// arguments and environment: owned strings, sorting, lookups that fail
use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    println!("{} arguments after the program name", args.len() - 1);
    let mut longest = "";
    for (i, a) in args.iter().enumerate().skip(1) {
        println!("  {}: {:?} ({} bytes, {} chars)", i, a, a.len(), a.chars().count());
        if a.len() > longest.len() { longest = a; }
    }
    let mut vars: Vec<(String, String)> = env::vars().collect();
    vars.sort();
    println!("{} variables", vars.len());
    for (k, v) in &vars { println!("  {}={}", k, v); }
    let joined: String = vars.iter().map(|(k, _)| k.to_lowercase()).collect::<Vec<_>>().join(":");
    println!("names: {:?}", joined);
    match env::var("MODE").as_deref() {
        Ok("strict") => {
            let home = env::var("HOME").expect("HOME must be set in strict mode");
            println!("home is {}", home);
        }
        Ok("count") => {
            let n: usize = env::var("COUNT").unwrap().parse().unwrap();
            println!("{}", longest.repeat(n));
        }
        Ok(other) => println!("mode {:?} ignored", other),
        Err(e) => println!("no mode: {}", e),
    }
}
