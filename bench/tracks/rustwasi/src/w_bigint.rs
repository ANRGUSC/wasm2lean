// big numbers as Vec<u32>: factorials, Fibonacci numbers and powers, printed in decimal
#[derive(Clone)]
struct Big(Vec<u32>);   // little endian, base 10^9

const BASE: u64 = 1_000_000_000;

impl Big {
    fn from(n: u32) -> Big { Big(vec![n]) }
    fn mul_small(&mut self, k: u32) {
        let mut carry = 0u64;
        for d in self.0.iter_mut() {
            let t = *d as u64 * k as u64 + carry;
            *d = (t % BASE) as u32;
            carry = t / BASE;
        }
        while carry > 0 { self.0.push((carry % BASE) as u32); carry /= BASE; }
    }
    fn add(&self, o: &Big) -> Big {
        let mut out = Vec::with_capacity(self.0.len().max(o.0.len()) + 1);
        let mut carry = 0u64;
        for i in 0..self.0.len().max(o.0.len()) {
            let t = *self.0.get(i).unwrap_or(&0) as u64 + *o.0.get(i).unwrap_or(&0) as u64 + carry;
            out.push((t % BASE) as u32);
            carry = t / BASE;
        }
        if carry > 0 { out.push(carry as u32); }
        Big(out)
    }
    fn mul(&self, o: &Big) -> Big {
        let mut out = vec![0u64; self.0.len() + o.0.len() + 1];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in o.0.iter().enumerate() {
                let t = out[i + j] + a as u64 * b as u64 + carry;
                out[i + j] = t % BASE;
                carry = t / BASE;
            }
            let mut k = i + o.0.len();
            while carry > 0 { let t = out[k] + carry; out[k] = t % BASE; carry = t / BASE; k += 1; }
        }
        while out.len() > 1 && *out.last().unwrap() == 0 { out.pop(); }
        Big(out.into_iter().map(|d| d as u32).collect())
    }
    fn to_string(&self) -> String {
        let mut s = format!("{}", self.0.last().unwrap());
        for d in self.0.iter().rev().skip(1) { s.push_str(&format!("{:09}", d)); }
        s
    }
    fn digit_sum(&self) -> u32 { self.to_string().bytes().map(|b| (b - b'0') as u32).sum() }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let what = args.get(1).map(String::as_str).unwrap_or("fact");
    let n: u32 = args.get(2).map(|s| s.parse().expect("the second argument must be a number")).unwrap_or(25);
    let r = match what {
        "fact" => { let mut b = Big::from(1); for k in 2..=n { b.mul_small(k); } b }
        "fib" => { let (mut a, mut b) = (Big::from(0), Big::from(1)); for _ in 0..n { let c = a.add(&b); a = b; b = c; } a }
        "pow2" => { let mut b = Big::from(1); for _ in 0..n { b.mul_small(2); } b }
        "square" => { let mut b = Big::from(3); for _ in 0..n { b = b.mul(&b); } b }
        _ => { eprintln!("usage: w_bigint fact|fib|pow2|square N"); std::process::exit(2) }
    };
    let s = r.to_string();
    println!("{}({}) has {} digits, digit sum {}", what, n, s.len(), r.digit_sum());
    if s.len() <= 120 { println!("{}", s) } else { println!("{}...{}", &s[..40], &s[s.len() - 40..]) }
}
