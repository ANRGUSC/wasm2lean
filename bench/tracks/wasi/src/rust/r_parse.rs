// parse the arguments as integers and floats; the exit code is the number of failures
fn main() {
    let mut failures = 0;
    let mut sum_i: i128 = 0;
    let mut sum_f = 0.0f64;
    for a in std::env::args().skip(1) {
        if let Ok(v) = a.parse::<i64>() {
            println!("{:>12} is the integer {} ({:#x}, {} bits set)", a, v, v, v.count_ones());
            sum_i += v as i128;
        } else if let Ok(v) = a.parse::<f64>() {
            println!("{:>12} is the float {:?} (rounded {:.3}, bits {:#018x})", a, v, v, v.to_bits());
            sum_f += v;
        } else if let Some(h) = a.strip_prefix("0x") {
            match u64::from_str_radix(h, 16) {
                Ok(v) => { println!("{:>12} is hex for {}", a, v); sum_i += v as i128; }
                Err(e) => { println!("{:>12} is bad hex: {}", a, e); failures += 1; }
            }
        } else {
            println!("{:>12} is not a number", a);
            failures += 1;
        }
    }
    println!("integer sum {}, float sum {:e}", sum_i, sum_f);
    std::process::exit(failures);
}
