// environment: all variables sorted, lookups of the names given as arguments
use std::env;
fn main() {
    let mut vars: Vec<(String, String)> = env::vars().collect();
    vars.sort();
    println!("{} variables", vars.len());
    for (k, v) in &vars {
        println!("{}={}", k, v);
    }
    let mut missing = 0;
    for name in env::args().skip(1) {
        match env::var(&name) {
            Ok(v) => println!("{} -> {:?}", name, v),
            Err(e) => { println!("{} -> error: {}", name, e); missing += 1; }
        }
    }
    std::process::exit(missing);
}
