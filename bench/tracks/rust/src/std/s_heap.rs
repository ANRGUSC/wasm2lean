// queues: binary heap, double-ended queue, stable sort with a key
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

fn gen(seed: u32) -> impl FnMut() -> u32 {
    let mut s = seed | 1;
    move || { s ^= s << 13; s ^= s >> 17; s ^= s << 5; s }
}

// @export top_k(i32,u100,u9)
#[no_mangle]
pub extern "C" fn top_k(seed: u32, n: u32, k: u32) -> u32 {
    let mut g = gen(seed);
    let mut heap = BinaryHeap::new();
    for _ in 0..n {
        heap.push(Reverse(g() % 10_000));
        if heap.len() > k as usize + 1 { heap.pop(); }
    }
    heap.into_sorted_vec().iter().fold(0u32, |a, r| a.wrapping_mul(31).wrapping_add(r.0))
}

// @export heap_sort_check(i32,u80)
#[no_mangle]
pub extern "C" fn heap_sort_check(seed: u32, n: u32) -> u32 {
    let mut g = gen(seed);
    let mut heap: BinaryHeap<u32> = (0..n).map(|_| g() % 500).collect();
    let mut prev = u32::MAX;
    let mut ok = 1;
    let mut acc = 0u32;
    while let Some(x) = heap.pop() { if x > prev { ok = 0; } prev = x; acc = acc.wrapping_add(x); }
    acc * 2 + ok
}

// @export deque_rotate(i32,u60,u60)
#[no_mangle]
pub extern "C" fn deque_rotate(seed: u32, n: u32, k: u32) -> u32 {
    let mut g = gen(seed);
    let mut d: VecDeque<u32> = VecDeque::new();
    for i in 0..n + 1 { if i % 3 == 0 { d.push_front(g() % 100); } else { d.push_back(g() % 100); } }
    d.rotate_left(k as usize % d.len());
    d.iter().fold(0u32, |a, &b| a.wrapping_mul(101).wrapping_add(b))
}

// @export sliding_max(i32,u80,r:1:8)
#[no_mangle]
pub extern "C" fn sliding_max(seed: u32, n: u32, w: u32) -> u32 {
    let mut g = gen(seed);
    let data: Vec<u32> = (0..n).map(|_| g() % 1000).collect();
    let mut dq: VecDeque<usize> = VecDeque::new();
    let mut acc = 0u32;
    for i in 0..data.len() {
        while dq.back().map_or(false, |&j| data[j] <= data[i]) { dq.pop_back(); }
        dq.push_back(i);
        if dq[0] + w as usize <= i { dq.pop_front(); }
        if i + 1 >= w as usize { acc = acc.wrapping_add(data[dq[0]]); }
    }
    acc
}

// @export stable_by_key(i32,u70)
#[no_mangle]
pub extern "C" fn stable_by_key(seed: u32, n: u32) -> u32 {
    let mut g = gen(seed);
    let mut v: Vec<(u32, u32)> = (0..n).map(|i| (g() % 8, i)).collect();
    v.sort_by_key(|p| p.0);
    v.windows(2).all(|w| w[0].0 < w[1].0 || (w[0].0 == w[1].0 && w[0].1 < w[1].1)) as u32
        + v.iter().fold(0u32, |a, p| a.wrapping_mul(17).wrapping_add(p.1))
}

// @export pop_empty(u3)
#[no_mangle]
pub extern "C" fn pop_empty(n: u32) -> u32 {
    let mut d: VecDeque<u32> = (0..n).collect();
    d.pop_front().unwrap() + d.pop_back().unwrap()
}
