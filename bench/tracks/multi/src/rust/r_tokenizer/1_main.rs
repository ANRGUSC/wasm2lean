// @build own
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

#[link(wasm_import_module = "lexer")]
extern "C" { fn feed(c: u32); fn finish() -> u64; }
static TEXTS: [&str; 4] = [
    "",
    "let x1 = 42 + y_2 * 1000;",
    "9 99 999 9999 a b c dd eee ffff   12abc abc12",
    "for i in 0..65536 { total += table[i % 17] ^ 305419896; } // wasm2lean links 2 modules",
];
#[no_mangle]
pub extern "C" fn lex(which: u32) -> u64 {
    for b in TEXTS[which as usize].bytes() { unsafe { feed(b as u32) } }
    unsafe { finish() }
}
/* the library keeps its counters between calls of one instantiation */
#[no_mangle]
pub extern "C" fn lex_twice(a: u32, b: u32) -> u64 { lex(a) ^ lex(b).rotate_left(7) }
