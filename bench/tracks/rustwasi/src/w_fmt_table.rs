// the formatting machinery: width, fill, alignment, precision, radix, exponent, Debug of structures
use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq)]
enum Shape { Circle { r: f64 }, Rect { w: f64, h: f64 }, Unit, Tagged(u8, &'static str) }

#[derive(Debug)]
struct Inventory { id: u32, shapes: Vec<Shape>, notes: BTreeMap<&'static str, Option<i16>>, pair: (char, bool) }

struct Money(i64);
impl fmt::Display for Money {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let s = format!("{}{}.{:02}", if self.0 < 0 { "-" } else { "" }, self.0.abs() / 100, self.0.abs() % 100);
        f.pad(&s)
    }
}

fn main() {
    let wide = std::env::args().nth(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(10);
    println!("[{:>w$}] [{:<w$}] [{:^w$}] [{:*^w$}]", "right", "left", "mid", "fill", w = wide);
    for n in [0i64, 7, -7, 255, 65535, i64::MAX, i64::MIN] {
        println!("{:>20} {:#x} {:#o} {:#b} {:+} {:08}", n, n, n & 0xff, n & 0x1f, n, n % 100000);
    }
    for x in [0.0f64, 1.0, -1.5, 3.14159265358979, 1e-7, 123456789.125, 2.5e300, f64::MIN_POSITIVE, f64::EPSILON] {
        println!("{:>14.3} {:e} {:12.4e} {:?} {}", x, x, x, x, x as f32);
    }
    for m in [Money(0), Money(123456), Money(-5), Money(99)] { println!("[{:>10}] [{:<10}] [{}]", m, m, m); }
    let mut notes = BTreeMap::new();
    notes.insert("count", Some(3));
    notes.insert("missing", None);
    notes.insert("low", Some(-32768));
    let inv = Inventory {
        id: 7,
        shapes: vec![Shape::Circle { r: 1.5 }, Shape::Rect { w: 2.0, h: 0.25 }, Shape::Unit, Shape::Tagged(9, "nine\t\"quoted\"")],
        notes,
        pair: ('\u{e9}', true),
    };
    println!("{:?}", inv);
    println!("{:#?}", inv);
    println!("{:?} {:?} {:?}", "tab\there", 'q', ["a", "b"]);
    println!("{:5}|{:<5}|{:^5}|{:>5}|", true, 'x', 1u8, "ab");
    println!("{:.0} {:.1} {:.2} {:.3}", 0.5, 0.25, 0.125, 0.0625);
    println!("{:.0} {:.0} {:.0} {:.0}", 1.5, 2.5, -0.5, 1e15 + 0.5);
    println!("{0} {0:?} {1:x} {1:X} {name}", "arg", 48879, name = wide);
    println!("{:10.3}|{:<10.3}|{:+.2e}|", 2.0f32 / 3.0, 1.0f32 / 3.0, 12345.678f32);
    println!("{:?} {:?} {:?}", u128::MAX, i128::MIN, 1u64 << 63);
    println!("{:p}", std::ptr::null::<u8>());
}
