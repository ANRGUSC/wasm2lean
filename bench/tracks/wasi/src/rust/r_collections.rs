// collections: word counts with a hash map and a tree map, vectors, strings
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::io::Read;
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut counts: HashMap<String, usize> = HashMap::new();
    for w in text.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()) {
        *counts.entry(w.to_lowercase()).or_insert(0) += 1;
    }
    let mut by_count: Vec<(&String, &usize)> = counts.iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    println!("{} distinct words", counts.len());
    for (w, c) in by_count.iter().take(5) {
        println!("{:>4} {}", c, w);
    }
    let mut by_len: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
    for w in counts.keys() {
        by_len.entry(w.len()).or_default().push(w);
    }
    for (len, ws) in by_len.iter_mut() {
        ws.sort();
        println!("length {}: {}", len, ws.join(" "));
    }
    let letters: HashSet<char> = text.chars().filter(|c| c.is_alphabetic()).collect();
    let mut ls: Vec<char> = letters.into_iter().collect();
    ls.sort();
    println!("letters: {}", ls.iter().collect::<String>());
    let mut q: VecDeque<usize> = (1..=6).collect();
    q.rotate_left(2);
    q.push_front(0);
    println!("deque: {:?}", q);
}
