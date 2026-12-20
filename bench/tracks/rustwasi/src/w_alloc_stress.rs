// the allocator under a random workload: blocks of many sizes allocated, resized and freed
use std::collections::VecDeque;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as u32
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let rounds: u32 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    let seed: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
    let mut rng = Lcg(seed);
    let mut live: VecDeque<Vec<u8>> = VecDeque::new();
    let (mut allocated, mut freed, mut resized, mut peak) = (0u64, 0u64, 0u32, 0usize);
    let mut check = 0u32;
    for round in 0..rounds {
        let r = rng.next();
        match r % 5 {
            0 | 1 => {
                let size = match (r >> 8) % 4 { 0 => r as usize % 16, 1 => r as usize % 300, 2 => r as usize % 5000, _ => 40_000 + r as usize % 40_000 };
                let fill = (round % 251) as u8;
                live.push_back(vec![fill; size]);
                allocated += size as u64;
            }
            2 => {
                if let Some(b) = live.pop_front() {
                    check = check.wrapping_mul(31).wrapping_add(b.iter().map(|&x| x as u32).sum::<u32>());
                    freed += b.len() as u64;
                }
            }
            3 => {
                if let Some(b) = live.back_mut() {
                    let n = b.len();
                    if r & 0x100 != 0 { b.resize(n * 2 + 7, 0xEE); } else { b.truncate(n / 2); b.shrink_to_fit(); }
                    resized += 1;
                }
            }
            _ => {
                let i = (r >> 8) as usize;
                if !live.is_empty() {
                    let k = i % live.len();
                    let b = live.swap_remove_back(k).unwrap();
                    check ^= b.len() as u32;
                    freed += b.len() as u64;
                }
            }
        }
        peak = peak.max(live.len());
    }
    let held: usize = live.iter().map(|b| b.len()).sum();
    println!("rounds {} seed {}", rounds, seed);
    println!("allocated {} bytes, freed {}, resized {} times", allocated, freed, resized);
    println!("live blocks {} (peak {}), bytes held {}", live.len(), peak, held);
    println!("check {:08x}", check);
}
