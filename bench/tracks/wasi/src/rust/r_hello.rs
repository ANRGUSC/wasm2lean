// hello: arguments
fn main() {
    let args: Vec<String> = std::env::args().collect();
    println!("hello, wasi (from Rust)");
    println!("{} argument(s) after the program name", args.len() - 1);
    for (i, a) in args.iter().enumerate().skip(1) {
        println!("  [{}] {:?} ({} bytes)", i, a, a.len());
    }
}
