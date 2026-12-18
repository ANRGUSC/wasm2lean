// shortest paths on a graph read from standard input: queue, binary heap, adjacency lists
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
use std::io::BufRead;

fn main() {
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    let mut label: Vec<String> = Vec::new();
    let mut adj: Vec<Vec<(usize, u64)>> = Vec::new();
    let mut id = |n: &str, adj: &mut Vec<Vec<(usize, u64)>>, label: &mut Vec<String>| -> usize {
        *names.entry(n.to_string()).or_insert_with(|| { adj.push(Vec::new()); label.push(n.to_string()); adj.len() - 1 })
    };
    let mut edges = 0;
    for (ln, line) in std::io::stdin().lock().lines().enumerate() {
        let line = line.unwrap();
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts.as_slice() {
            [] => continue,
            [a, b, w] => {
                let w: u64 = w.parse().unwrap_or_else(|_| { eprintln!("line {}: bad weight {:?}", ln + 1, w); std::process::exit(3) });
                let (x, y) = (id(a, &mut adj, &mut label), id(b, &mut adj, &mut label));
                adj[x].push((y, w));
                adj[y].push((x, w));
                edges += 1;
            }
            _ => panic!("line {}: expected `from to weight`, got {} fields", ln + 1, parts.len()),
        }
    }
    println!("{} nodes, {} edges", adj.len(), edges);
    if adj.is_empty() { return }
    let start = 0;
    // breadth first: number of hops
    let mut hops = vec![usize::MAX; adj.len()];
    let mut q = VecDeque::new();
    hops[start] = 0;
    q.push_back(start);
    while let Some(u) = q.pop_front() {
        for &(v, _) in &adj[u] { if hops[v] == usize::MAX { hops[v] = hops[u] + 1; q.push_back(v); } }
    }
    // Dijkstra: distance
    let mut dist = vec![u64::MAX; adj.len()];
    let mut heap = BinaryHeap::new();
    dist[start] = 0;
    heap.push(Reverse((0u64, start)));
    while let Some(Reverse((d, u))) = heap.pop() {
        if d > dist[u] { continue }
        for &(v, w) in &adj[u] {
            let nd = d + w;
            if nd < dist[v] { dist[v] = nd; heap.push(Reverse((nd, v))); }
        }
    }
    for i in 0..adj.len() {
        if hops[i] == usize::MAX { println!("{}: unreachable from {}", label[i], label[start]) }
        else { println!("{}: {} hops, distance {}", label[i], hops[i], dist[i]) }
    }
    let far = (0..adj.len()).filter(|&i| dist[i] != u64::MAX).max_by_key(|&i| (dist[i], Reverse(i))).unwrap();
    println!("farthest: {}", label[far]);
}
