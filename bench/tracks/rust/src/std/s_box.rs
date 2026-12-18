// Box: a linked list and a binary search tree, built, walked and dropped on every call
struct Node { v: i32, next: Option<Box<Node>> }

fn list(seed: u32, n: u32) -> Option<Box<Node>> {
    let mut head = None;
    let mut s = seed;
    for _ in 0..n {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223);
        head = Some(Box::new(Node { v: (s >> 20) as i32, next: head }));
    }
    head
}

// @export list_sum(i32,u120)
#[no_mangle]
pub extern "C" fn list_sum(seed: u32, n: u32) -> i32 {
    let l = list(seed, n);
    let mut cur = &l;
    let mut acc = 0i32;
    while let Some(node) = cur { acc = acc.wrapping_add(node.v); cur = &node.next; }
    acc
}

// @export list_reverse_head(i32,u80)
#[no_mangle]
pub extern "C" fn list_reverse_head(seed: u32, n: u32) -> i32 {
    let mut cur = list(seed, n);
    let mut prev = None;
    while let Some(mut node) = cur { cur = node.next.take(); node.next = prev; prev = Some(node); }
    prev.map(|n| n.v).unwrap_or(-1)
}

#[derive(Default)]
struct Tree { root: Option<Box<TNode>>, size: u32 }
struct TNode { key: i32, left: Option<Box<TNode>>, right: Option<Box<TNode>> }

impl Tree {
    fn insert(&mut self, key: i32) {
        let mut slot = &mut self.root;
        while let Some(node) = slot {
            if key == node.key { return; }
            slot = if key < node.key { &mut node.left } else { &mut node.right };
        }
        *slot = Some(Box::new(TNode { key, left: None, right: None }));
        self.size += 1;
    }
    fn depth(n: &Option<Box<TNode>>) -> u32 {
        match n { None => 0, Some(b) => 1 + Self::depth(&b.left).max(Self::depth(&b.right)) }
    }
    fn contains(&self, key: i32) -> bool {
        let mut cur = &self.root;
        while let Some(n) = cur {
            if key == n.key { return true; }
            cur = if key < n.key { &n.left } else { &n.right };
        }
        false
    }
}

fn tree(seed: u32, n: u32) -> Tree {
    let mut t = Tree::default();
    let mut s = seed;
    for _ in 0..n { s = s.wrapping_mul(22695477).wrapping_add(1); t.insert((s >> 22) as i32); }
    t
}

// @export tree_shape(i32,u150)
#[no_mangle]
pub extern "C" fn tree_shape(seed: u32, n: u32) -> u32 {
    let t = tree(seed, n);
    t.size * 100 + Tree::depth(&t.root)
}

// @export tree_contains(i32,u100,u1023)
#[no_mangle]
pub extern "C" fn tree_contains(seed: u32, n: u32, key: i32) -> u32 { tree(seed, n).contains(key) as u32 }

// @export boxed_swap(i64,i64)
#[no_mangle]
pub extern "C" fn boxed_swap(a: i64, b: i64) -> i64 {
    let (mut x, mut y) = (Box::new(a), Box::new(b));
    std::mem::swap(&mut x, &mut y);
    *x - (*y >> 1)
}

// @export unwrap_head(i32,u3)
#[no_mangle]
pub extern "C" fn unwrap_head(seed: u32, n: u32) -> i32 { list(seed, n).unwrap().v }
