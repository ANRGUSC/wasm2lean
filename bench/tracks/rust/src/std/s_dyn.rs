// dynamic dispatch through boxes: trait objects in a Vec, boxed closures, downcasts
use std::any::Any;

trait Shape { fn area2(&self) -> i64; fn sides(&self) -> u32; }
struct Sq(i32);
struct Re(i32, i32);
struct Ci(i32);
impl Shape for Sq { fn area2(&self) -> i64 { 2 * self.0 as i64 * self.0 as i64 } fn sides(&self) -> u32 { 4 } }
impl Shape for Re { fn area2(&self) -> i64 { 2 * self.0 as i64 * self.1 as i64 } fn sides(&self) -> u32 { 4 } }
impl Shape for Ci { fn area2(&self) -> i64 { 6 * self.0 as i64 * self.0 as i64 } fn sides(&self) -> u32 { 0 } }

fn shapes(seed: u32, n: u32) -> Vec<Box<dyn Shape>> {
    let mut s = seed;
    (0..n).map(|_| {
        s = s.wrapping_mul(1103515245).wrapping_add(12345);
        let a = ((s >> 16) & 63) as i32;
        match s % 3 { 0 => Box::new(Sq(a)) as Box<dyn Shape>, 1 => Box::new(Re(a, a + 2)), _ => Box::new(Ci(a)) }
    }).collect()
}

// @export total_area(i32,u60)
#[no_mangle]
pub extern "C" fn total_area(seed: u32, n: u32) -> i64 { shapes(seed, n).iter().map(|s| s.area2()).sum() }

// @export count_sides(i32,u60)
#[no_mangle]
pub extern "C" fn count_sides(seed: u32, n: u32) -> u32 { shapes(seed, n).iter().map(|s| s.sides()).sum() }

// @export pipeline(i32,u7)
#[no_mangle]
pub extern "C" fn pipeline(x: i32, which: u32) -> i32 {
    let mut stages: Vec<Box<dyn Fn(i32) -> i32>> = Vec::new();
    if which & 1 != 0 { stages.push(Box::new(|v| v.wrapping_add(10))); }
    if which & 2 != 0 { stages.push(Box::new(move |v| v.wrapping_mul(which as i32))); }
    if which & 4 != 0 { stages.push(Box::new(|v| v ^ 0x5555)); }
    stages.iter().fold(x, |acc, f| f(acc))
}

// @export downcast(u3,i32)
#[no_mangle]
pub extern "C" fn downcast(kind: u32, v: i32) -> i32 {
    let boxed: Box<dyn Any> = match kind { 0 => Box::new(v), 1 => Box::new(v as i64 * 2), 2 => Box::new(String::from("text")), _ => Box::new(()) };
    if let Some(i) = boxed.downcast_ref::<i32>() { *i }
    else if let Some(l) = boxed.downcast_ref::<i64>() { (*l >> 1) as i32 + 1 }
    else if let Some(s) = boxed.downcast_ref::<String>() { s.len() as i32 }
    else { -1 }
}

// @export fn_mut_counter(u50)
#[no_mangle]
pub extern "C" fn fn_mut_counter(n: u32) -> u32 {
    let mut calls = 0u32;
    let mut step: Box<dyn FnMut(u32) -> u32> = Box::new(|x| { calls += 1; x.wrapping_mul(31).wrapping_add(calls) });
    let mut v = 1;
    for _ in 0..n { v = step(v); }
    drop(step);
    v ^ calls
}

// @export sort_by_area(i32,u30)
#[no_mangle]
pub extern "C" fn sort_by_area(seed: u32, n: u32) -> i64 {
    let mut v = shapes(seed, n + 1);
    v.sort_by_key(|s| s.area2());
    v[0].area2() * 1000 + v[v.len() - 1].sides() as i64
}
