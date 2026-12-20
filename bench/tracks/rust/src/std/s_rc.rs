// shared ownership: Rc, Weak, RefCell, and the order in which things are dropped
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

struct Tracker<'a> { id: u32, log: &'a Cell<u32> }
impl Drop for Tracker<'_> { fn drop(&mut self) { self.log.set(self.log.get() * 10 + self.id); } }

// @export drop_order(u3)
#[no_mangle]
pub extern "C" fn drop_order(mode: u32) -> u32 {
    let log = Cell::new(0);
    {
        let a = Tracker { id: 1, log: &log };
        let b = Tracker { id: 2, log: &log };
        let c = Box::new(Tracker { id: 3, log: &log });
        match mode { 0 => drop(a), 1 => { drop(c); drop(b); } 2 => std::mem::forget(b), _ => {} }
    }
    log.get()
}

// @export rc_counts(u6)
#[no_mangle]
pub extern "C" fn rc_counts(n: u32) -> u32 {
    let base = Rc::new(5u32);
    let clones: Vec<Rc<u32>> = (0..n).map(|_| Rc::clone(&base)).collect();
    let weak = Rc::downgrade(&base);
    let strong = Rc::strong_count(&base) as u32;
    drop(clones);
    strong * 100 + Rc::strong_count(&base) as u32 * 10 + weak.upgrade().map(|r| *r).unwrap_or(0)
}

struct Graph { value: u32, edges: RefCell<Vec<Weak<Graph>>> }

// @export ring_walk(u12,u40)
#[no_mangle]
pub extern "C" fn ring_walk(n: u32, steps: u32) -> u32 {
    let nodes: Vec<Rc<Graph>> = (0..n + 1).map(|i| Rc::new(Graph { value: i * i + 1, edges: RefCell::new(Vec::new()) })).collect();
    for i in 0..nodes.len() { nodes[i].edges.borrow_mut().push(Rc::downgrade(&nodes[(i + 1) % nodes.len()])); }
    let mut cur = Rc::clone(&nodes[0]);
    let mut acc = 0u32;
    for _ in 0..steps {
        acc = acc.wrapping_mul(3).wrapping_add(cur.value);
        let next = cur.edges.borrow()[0].upgrade().unwrap();
        cur = next;
    }
    acc
}

// @export weak_dead(u2)
#[no_mangle]
pub extern "C" fn weak_dead(keep: u32) -> u32 {
    let w;
    let kept;
    {
        let r = Rc::new(41u32);
        w = Rc::downgrade(&r);
        kept = if keep == 1 { Some(r) } else { None };
    }
    let alive = w.upgrade().map(|r| *r + 1).unwrap_or(0);
    alive + kept.map(|r| *r).unwrap_or(0)
}

// @export shared_counter(u30)
#[no_mangle]
pub extern "C" fn shared_counter(n: u32) -> u32 {
    let counter = Rc::new(RefCell::new(0u32));
    let adders: Vec<Box<dyn Fn(u32)>> = (0..3).map(|k| {
        let c = Rc::clone(&counter);
        Box::new(move |x: u32| *c.borrow_mut() += x * (k + 1)) as Box<dyn Fn(u32)>
    }).collect();
    for i in 0..n { adders[i as usize % 3](i); }
    let total = *counter.borrow();
    total
}

// @export try_unwrap(u2)
#[no_mangle]
pub extern "C" fn try_unwrap(extra: u32) -> u32 {
    let r = Rc::new(String::from("only"));
    let other = if extra == 1 { Some(Rc::clone(&r)) } else { None };
    let n = match Rc::try_unwrap(r) { Ok(s) => s.len() as u32, Err(r) => 100 + Rc::strong_count(&r) as u32 };
    n + other.map(|o| o.len() as u32).unwrap_or(0)
}
