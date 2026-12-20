// an ordered tree of boxes: insert, remove, walk, height; the keys come from standard input
use std::io::Read;

struct Node { key: i64, count: u32, left: Option<Box<Node>>, right: Option<Box<Node>> }

fn insert(t: &mut Option<Box<Node>>, key: i64) {
    match t {
        None => *t = Some(Box::new(Node { key, count: 1, left: None, right: None })),
        Some(n) => if key < n.key { insert(&mut n.left, key) } else if key > n.key { insert(&mut n.right, key) } else { n.count += 1 },
    }
}

fn take_min(t: &mut Option<Box<Node>>) -> Option<Box<Node>> {
    if t.as_ref()?.left.is_some() { take_min(&mut t.as_mut().unwrap().left) }
    else { let mut n = t.take()?; *t = n.right.take(); Some(n) }
}

fn remove(t: &mut Option<Box<Node>>, key: i64) -> bool {
    match t {
        None => false,
        Some(n) if key < n.key => remove(&mut n.left, key),
        Some(n) if key > n.key => remove(&mut n.right, key),
        Some(_) => {
            let mut n = t.take().unwrap();
            *t = match (n.left.take(), n.right.take()) {
                (None, r) => r,
                (l, None) => l,
                (l, r) => { let mut r = r; let mut m = take_min(&mut r).unwrap(); m.left = l; m.right = r; Some(m) }
            };
            true
        }
    }
}

fn walk(t: &Option<Box<Node>>, out: &mut Vec<(i64, u32)>) {
    if let Some(n) = t { walk(&n.left, out); out.push((n.key, n.count)); walk(&n.right, out); }
}

fn height(t: &Option<Box<Node>>) -> usize { t.as_ref().map_or(0, |n| 1 + height(&n.left).max(height(&n.right))) }

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).expect("standard input is not UTF-8");
    let mut root = None;
    let mut removed = 0;
    for word in text.split_whitespace() {
        if let Some(k) = word.strip_prefix('!') {
            if remove(&mut root, k.parse().expect("a key to remove")) { removed += 1 }
        } else {
            insert(&mut root, word.parse().unwrap_or_else(|e| panic!("bad key {:?}: {}", word, e)));
        }
    }
    let mut keys = Vec::new();
    walk(&root, &mut keys);
    println!("{} keys, height {}, removed {}", keys.len(), height(&root), removed);
    println!("{}", keys.iter().map(|(k, c)| if *c > 1 { format!("{}x{}", k, c) } else { k.to_string() }).collect::<Vec<_>>().join(" "));
    if let (Some(lo), Some(hi)) = (keys.first(), keys.last()) { println!("min {} max {}", lo.0, hi.0) }
}
