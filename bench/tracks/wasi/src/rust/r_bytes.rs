// checksums of standard input and a binary transformation on standard output
use std::io::{Read, Write};
fn crc32(data: &[u8]) -> u32 {
    let mut c = 0xffff_ffffu32;
    for &b in data {
        c ^= b as u32;
        for _ in 0..8 { c = (c >> 1) ^ (0xedb8_8320 & (0u32.wrapping_sub(c & 1))); }
    }
    !c
}
fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &x in data { a = (a + x as u32) % 65521; b = (b + a) % 65521; }
    (b << 16) | a
}
fn fnv1a64(data: &[u8]) -> u64 {
    data.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3))
}
fn main() {
    let mut data = Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    eprintln!("{} bytes", data.len());
    eprintln!("crc32   {:08x}", crc32(&data));
    eprintln!("adler32 {:08x}", adler32(&data));
    eprintln!("fnv1a64 {:016x}", fnv1a64(&data));
    let mut hist = [0usize; 4];
    for &b in &data { hist[(b >> 6) as usize] += 1; }
    eprintln!("by top two bits: {:?}", hist);
    let out: Vec<u8> = data.iter().enumerate().map(|(i, &b)| b ^ (i as u8).wrapping_mul(31)).collect();
    std::io::stdout().write_all(&out).unwrap();
}
