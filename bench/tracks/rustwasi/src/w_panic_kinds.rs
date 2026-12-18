// every ordinary way a Rust program panics; the message goes to standard error and the
// program aborts
use std::cell::RefCell;
use std::collections::HashMap;

fn depth(n: u32) -> u32 { if n == 0 { panic!("bottom reached") } else { depth(n - 1) + 1 } }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let kind = args.get(1).map(String::as_str).unwrap_or("none");
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
    println!("kind: {}", kind);
    let v = vec![10u32, 20, 30];
    match kind {
        "none" => println!("no panic"),
        "explicit" => panic!("explicit panic with a number: {} and a string: {:?}", n, kind),
        "unwrap-none" => { let o: Option<u32> = v.get(n + 3).copied(); println!("{}", o.unwrap()); }
        "expect-err" => { let r: Result<u32, String> = Err(format!("code {}", n)); println!("{}", r.expect("the result should be there")); }
        "unwrap-err" => { let r: Result<u32, std::num::ParseIntError> = "12x".parse::<u32>(); println!("{}", r.unwrap()); }
        "index" => println!("{}", v[n + 3]),
        "slice" => println!("{:?}", &v[2..n + 4]),
        "slice-order" => { let (a, b) = (n + 2, n + 1); println!("{:?}", &v[a..b]); }
        "div-zero" => println!("{}", 100 / (n as u32)),
        "rem-zero" => println!("{}", 100 % (n as i32)),
        "overflow" => { let x: u8 = 250; println!("{}", x.checked_add(n as u8 + 10).expect("u8 overflow")); }
        "str-boundary" => { let s = "héllo"; println!("{}", &s[..n + 2]); }
        "refcell" => { let c = RefCell::new(5); let _a = c.borrow_mut(); let b = c.borrow_mut(); println!("{}", *b); }
        "assert" => assert!(v.len() == n, "length was {} but {} was wanted", v.len(), n),
        "assert-eq" => assert_eq!(v[0] + v[1], v[2] + n as u32, "sums differ"),
        "unreachable" => { if v.len() == 3 { unreachable!("the vector has three entries") } }
        "map-key" => { let mut m = HashMap::new(); m.insert("a", 1); println!("{}", m["b"]); }
        "copy-len" => { let mut a = [0u8; 4]; a.copy_from_slice(&[1, 2, 3][..n + 3]); println!("{:?}", a); }
        "deep" => println!("{}", depth(50)),
        "char" => println!("{}", char::from_digit(n as u32 + 40, 10).unwrap()),
        "todo" => todo!("this branch was never written"),
        other => { eprintln!("unknown kind {}", other); std::process::exit(2) }
    }
    println!("end");
}
