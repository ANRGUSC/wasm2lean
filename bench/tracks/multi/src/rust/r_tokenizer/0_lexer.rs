// @build own
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[derive(Clone, Copy, PartialEq)]
enum St { Start, Num, Ident, Space }
struct Lexer { st: St, tokens: u32, nums: u32, idents: u32, value: u64, sum: u64, longest: u32, cur: u32 }
static mut LX: Lexer = Lexer { st: St::Start, tokens: 0, nums: 0, idents: 0, value: 0, sum: 0, longest: 0, cur: 0 };
#[allow(static_mut_refs)]
fn lx() -> &'static mut Lexer { unsafe { &mut LX } }
fn close(l: &mut Lexer) {
    match l.st { St::Num => { l.nums += 1; l.sum = l.sum.wrapping_add(l.value); } St::Ident => l.idents += 1, _ => return }
    l.tokens += 1;
    if l.cur > l.longest { l.longest = l.cur; }
    l.cur = 0; l.value = 0;
}
#[no_mangle]
pub extern "C" fn feed(c: u32) {
    let l = lx();
    let c = c as u8;
    let next = if c.is_ascii_digit() && l.st != St::Ident { St::Num } else if c.is_ascii_alphanumeric() || c == b'_' { St::Ident } else { St::Space };
    if next != l.st { close(l); }
    l.st = next;
    if next == St::Num { l.value = l.value.wrapping_mul(10).wrapping_add((c - b'0') as u64); }
    if next != St::Space { l.cur += 1; }
}
#[no_mangle]
pub extern "C" fn finish() -> u64 {
    let l = lx();
    close(l);
    l.st = St::Start;
    (l.tokens as u64) | (l.nums as u64) << 12 | (l.idents as u64) << 24 | (l.longest as u64) << 36 | (l.sum & 0xffff) << 48
}
