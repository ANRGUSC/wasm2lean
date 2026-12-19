// iterators and integer arithmetic: primes, Collatz, checked and wrapping operations
fn collatz(mut n: u64) -> u32 {
    let mut steps = 0;
    while n != 1 { n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 }; steps += 1; }
    steps
}
fn main() {
    let limit: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    let primes: Vec<u64> = (2..limit).filter(|n| (2..*n).take_while(|d| d * d <= *n).all(|d| n % d != 0)).collect();
    println!("{} primes below {}, the last five: {:?}", primes.len(), limit, &primes[primes.len().saturating_sub(5)..]);
    let (best, steps) = (1..limit).map(|n| (n, collatz(n))).max_by_key(|&(n, s)| (s, std::cmp::Reverse(n))).unwrap();
    println!("longest Collatz chain below {}: {} with {} steps", limit, best, steps);
    let squares: u64 = (1..=limit).map(|x| x * x).sum();
    println!("sum of squares: {}", squares);
    let fact = (1..=limit).try_fold(1u64, |acc, x| acc.checked_mul(x));
    println!("factorial of {} fits in 64 bits: {}", limit, fact.is_some());
    let wrapped = (1..=limit).fold(1u64, |acc, x| acc.wrapping_mul(x | 1));
    println!("wrapping product of the odd parts: {:#018x}", wrapped);
    let pairs: Vec<(u64, char)> = primes.iter().copied().zip("wasm".chars().cycle()).skip(3).step_by(4).take(4).collect();
    println!("zipped: {:?}", pairs);
    let s: String = primes.iter().take(8).map(|p| p.to_string()).collect::<Vec<_>>().join("-");
    println!("{}", s);
    println!("i32::MAX + 1 wraps to {}, saturates to {}", i32::MAX.wrapping_add(1), i32::MAX.saturating_add(1));
}
