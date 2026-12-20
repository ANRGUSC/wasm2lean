// a small stack machine: the program is read from standard input, one instruction per line
use std::collections::HashMap;
use std::io::BufRead;

#[derive(Debug, Clone)]
enum Op { Push(i64), Add, Sub, Mul, Div, Dup, Swap, Drop, Over, Print, Jmp(String), Jz(String), Call(String), Ret, Store(usize), Load(usize), Halt }

#[derive(Debug)]
enum Fault { Underflow(usize), BadLabel(String), Overflow(usize), Steps, BadCell(usize) }

fn parse(src: &[String]) -> Result<(Vec<Op>, HashMap<String, usize>), String> {
    let (mut ops, mut labels) = (Vec::new(), HashMap::new());
    for (n, line) in src.iter().enumerate() {
        let line = line.split('#').next().unwrap().trim();
        if line.is_empty() { continue }
        if let Some(l) = line.strip_suffix(':') { labels.insert(l.to_string(), ops.len()); continue }
        let mut it = line.split_whitespace();
        let (name, arg) = (it.next().unwrap(), it.next());
        let need = |what: &str| arg.map(str::to_string).ok_or(format!("line {}: {} needs {}", n + 1, name, what));
        ops.push(match name {
            "push" => Op::Push(need("a number")?.parse().map_err(|e| format!("line {}: {}", n + 1, e))?),
            "add" => Op::Add, "sub" => Op::Sub, "mul" => Op::Mul, "div" => Op::Div,
            "dup" => Op::Dup, "swap" => Op::Swap, "drop" => Op::Drop, "over" => Op::Over, "print" => Op::Print,
            "jmp" => Op::Jmp(need("a label")?), "jz" => Op::Jz(need("a label")?), "call" => Op::Call(need("a label")?),
            "ret" => Op::Ret, "halt" => Op::Halt,
            "store" => Op::Store(need("a cell")?.parse().map_err(|e| format!("line {}: {}", n + 1, e))?),
            "load" => Op::Load(need("a cell")?.parse().map_err(|e| format!("line {}: {}", n + 1, e))?),
            other => return Err(format!("line {}: unknown instruction {:?}", n + 1, other)),
        });
    }
    Ok((ops, labels))
}

fn run(ops: &[Op], labels: &HashMap<String, usize>, limit: usize) -> Result<Vec<i64>, Fault> {
    let (mut st, mut calls, mut cells, mut pc, mut steps) = (Vec::<i64>::new(), Vec::new(), vec![0i64; 8], 0, 0);
    let target = |l: &String| labels.get(l).copied().ok_or_else(|| Fault::BadLabel(l.clone()));
    while pc < ops.len() {
        steps += 1;
        if steps > limit { return Err(Fault::Steps) }
        let at = pc;
        pc += 1;
        macro_rules! pop { () => { st.pop().ok_or(Fault::Underflow(at))? } }
        match &ops[at] {
            Op::Push(v) => st.push(*v),
            Op::Add => { let (b, a) = (pop!(), pop!()); st.push(a.checked_add(b).ok_or(Fault::Overflow(at))?) }
            Op::Sub => { let (b, a) = (pop!(), pop!()); st.push(a.checked_sub(b).ok_or(Fault::Overflow(at))?) }
            Op::Mul => { let (b, a) = (pop!(), pop!()); st.push(a.checked_mul(b).ok_or(Fault::Overflow(at))?) }
            // a division by zero is left to panic
            Op::Div => { let (b, a) = (pop!(), pop!()); st.push(a / b) }
            Op::Dup => { let a = *st.last().ok_or(Fault::Underflow(at))?; st.push(a) }
            Op::Swap => { let (b, a) = (pop!(), pop!()); st.push(b); st.push(a) }
            Op::Over => { let a = st[st.len() - 2]; st.push(a) }
            Op::Drop => { pop!(); }
            Op::Print => println!("{}", pop!()),
            Op::Jmp(l) => pc = target(l)?,
            Op::Jz(l) => { if pop!() == 0 { pc = target(l)? } }
            Op::Call(l) => { calls.push(pc); pc = target(l)? }
            Op::Ret => pc = calls.pop().ok_or(Fault::Underflow(at))?,
            Op::Store(c) => { let v = pop!(); *cells.get_mut(*c).ok_or(Fault::BadCell(*c))? = v }
            Op::Load(c) => st.push(*cells.get(*c).ok_or(Fault::BadCell(*c))?),
            Op::Halt => break,
        }
    }
    Ok(st)
}

fn main() {
    let limit: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(100_000);
    let src: Vec<String> = std::io::stdin().lock().lines().map(|l| l.expect("a line of text")).collect();
    let (ops, labels) = match parse(&src) { Ok(p) => p, Err(e) => { eprintln!("{}", e); std::process::exit(2) } };
    match run(&ops, &labels, limit) {
        Ok(st) => println!("halted, stack {:?}", st),
        Err(f) => { eprintln!("fault: {:?}", f); std::process::exit(3) }
    }
}
