// formatting: widths, precision, radix, floats, debug output
#[derive(Debug, Clone, PartialEq)]
struct Point { x: f64, y: f64, label: Option<&'static str> }
fn main() {
    let n = 48879u32;
    println!("[{:>8}] [{:<8}] [{:^8}] [{:08}] [{:+}]", n, n, n, n, n);
    println!("[{:x}] [{:#X}] [{:o}] [{:#b}] [{:#010x}]", n, n, n, n & 0xff, n);
    let xs = [0.0f64, -0.0, 1.0, 0.1, 1.0 / 3.0, 2.5e-10, 6.02214076e23, 123456789.125, f64::INFINITY, f64::NAN, f64::MIN_POSITIVE];
    for x in xs {
        println!("{} | {:.3} | {:e} | {:10.2} | {:?}", x, x, x, x, x);
    }
    let fs = [0.1f32, 16777217.0, 3.4028235e38, 1.0e-45];
    for f in fs { println!("{} {:?} {:.2e}", f, f, f); }
    let p = Point { x: 1.5, y: -2.25, label: Some("corner") };
    println!("{:?}", p);
    println!("{:#?}", Point { label: None, ..p.clone() });
    println!("{:?} {:?} {:?}", "quote\"d\ttab", 'c', (1u8, -2i64, [3u16; 3]));
    println!("{:5}|{:<5}|{:>5}|{:.2}|", "ab", "cd", "ef", "truncated");
    println!("{}", i128::MIN);
    println!("{:e} {:.0} {:.1}", 1234.5f64, 0.5f64, 0.25f64);
    println!("{} {}", u64::MAX as f64, (0.1f64 + 0.2).to_bits());
}
