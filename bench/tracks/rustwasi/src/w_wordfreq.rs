// word counts with a hash map (whose order is random, so everything printed is sorted)
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Read;

fn main() {
    let top: usize = std::env::args().nth(1).map(|s| s.parse().expect("the number of words to show")).unwrap_or(5);
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut counts: HashMap<String, usize> = HashMap::new();
    let mut first_seen: HashMap<String, usize> = HashMap::new();
    let mut total = 0;
    for (i, w) in text.split(|c: char| !c.is_alphabetic() && c != '\'').filter(|w| !w.is_empty()).enumerate() {
        let w = w.to_lowercase();
        first_seen.entry(w.clone()).or_insert(i);
        *counts.entry(w).or_default() += 1;
        total += 1;
    }
    println!("{} words, {} distinct", total, counts.len());
    let mut order: Vec<(&String, &usize)> = counts.iter().collect();
    order.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (w, c) in order.iter().take(top) { println!("{:>5}  {}", c, w); }
    let mut by_letter: BTreeMap<char, Vec<&str>> = BTreeMap::new();
    for w in counts.keys() { by_letter.entry(w.chars().next().unwrap()).or_default().push(w); }
    for (l, ws) in by_letter.iter_mut() { ws.sort(); println!("{}: {}", l, ws.join(" ")); }
    let once: HashSet<&String> = counts.iter().filter(|(_, &c)| c == 1).map(|(w, _)| w).collect();
    let mut once: Vec<&&String> = once.iter().collect();
    once.sort_by_key(|w| first_seen[**w]);
    println!("said once, in order: {:?}", once.iter().take(8).collect::<Vec<_>>());
    let longest = counts.keys().max_by(|a, b| a.chars().count().cmp(&b.chars().count()).then(b.cmp(a)));
    println!("longest: {}", longest.expect("no words at all"));
}
