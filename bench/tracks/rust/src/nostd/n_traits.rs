// trait objects (indirect calls), generics and closures without an allocator
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

trait Op { fn apply(&self, x: i32) -> i32; }
struct AddN(i32);
struct MulN(i32);
struct Clamp(i32, i32);
struct Neg;
impl Op for AddN { fn apply(&self, x: i32) -> i32 { x.wrapping_add(self.0) } }
impl Op for MulN { fn apply(&self, x: i32) -> i32 { x.wrapping_mul(self.0) } }
impl Op for Clamp { fn apply(&self, x: i32) -> i32 { x.clamp(self.0, self.1) } }
impl Op for Neg { fn apply(&self, x: i32) -> i32 { x.wrapping_neg() } }

fn pick(which: u32, k: i32) -> &'static dyn Op {
    static NEG: Neg = Neg;
    static ADD3: AddN = AddN(3);
    static MUL5: MulN = MulN(5);
    static CL: Clamp = Clamp(-100, 100);
    let _ = k;
    match which % 4 { 0 => &NEG, 1 => &ADD3, 2 => &MUL5, _ => &CL }
}

// @export dispatch(u7,i32)
#[no_mangle]
pub extern "C" fn dispatch(which: u32, x: i32) -> i32 { pick(which, x).apply(x) }

// @export chain(u7,u7,i32)
#[no_mangle]
pub extern "C" fn chain(a: u32, b: u32, x: i32) -> i32 { pick(b, x).apply(pick(a, x).apply(x)) }

fn twice<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 { f(f(x)) }

// @export closures(i32,i32)
#[no_mangle]
pub extern "C" fn closures(x: i32, k: i32) -> i32 {
    let add = |v: i32| v.wrapping_add(k);
    let sq = |v: i32| v.wrapping_mul(v);
    twice(add, x) ^ twice(sq, x)
}

fn largest<T: PartialOrd + Copy>(xs: &[T]) -> T {
    let mut m = xs[0];
    for &x in xs { if x > m { m = x; } }
    m
}

// @export generic_max(i32,i32,i32)
#[no_mangle]
pub extern "C" fn generic_max(a: i32, b: i32, c: i32) -> i32 {
    largest(&[a, b, c]) - (largest(&[a as u32, b as u32, c as u32]) as i32)
}

// @export fn_pointer(u5,i32)
#[no_mangle]
pub extern "C" fn fn_pointer(which: u32, x: i32) -> i32 {
    fn inc(x: i32) -> i32 { x.wrapping_add(1) }
    fn dbl(x: i32) -> i32 { x.wrapping_mul(2) }
    fn zero(_: i32) -> i32 { 0 }
    let table: [fn(i32) -> i32; 3] = [inc, dbl, zero];
    table[which as usize % 3](x)
}
