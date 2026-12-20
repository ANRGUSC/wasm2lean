// destructors: the order they run in, and that none runs after an abort
struct Noisy(&'static str);
impl Drop for Noisy {
    fn drop(&mut self) { println!("drop {}", self.0); }
}

struct Pair { _a: Noisy, _b: Noisy }

fn make(name: &'static str) -> Noisy { println!("make {}", name); Noisy(name) }

fn scope(stop: &str) {
    let _first = make("first");
    {
        let _inner = make("inner");
        if stop == "inner" { panic!("stopped inside the inner scope") }
    }
    let boxed = Box::new(make("boxed"));
    let pair = Pair { _a: make("pair.a"), _b: make("pair.b") };
    let v = vec![make("v0"), make("v1"), make("v2")];
    if stop == "exit" { std::process::exit(4) }
    drop(boxed);
    let moved = pair;
    std::mem::forget(make("forgotten"));
    if stop == "late" { let none: Option<u8> = None; none.unwrap(); }
    drop(v);
    let _last = make("last");
    println!("end of scope ({})", std::mem::size_of_val(&moved));
}

fn main() {
    let stop = std::env::args().nth(1).unwrap_or_default();
    let _outer = make("outer");
    scope(&stop);
    println!("back in main");
}
