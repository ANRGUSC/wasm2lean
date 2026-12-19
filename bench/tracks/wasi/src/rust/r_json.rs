// a small JSON reader and pretty printer for standard input
use std::io::Read;
#[derive(Debug)]
enum J { Null, Bool(bool), Num(f64), Str(String), Arr(Vec<J>), Obj(Vec<(String, J)>) }
struct P<'a> { s: &'a [u8], i: usize }
impl<'a> P<'a> {
    fn ws(&mut self) { while self.i < self.s.len() && (self.s[self.i] as char).is_whitespace() { self.i += 1; } }
    fn eat(&mut self, c: u8) -> Result<(), String> {
        self.ws();
        if self.i < self.s.len() && self.s[self.i] == c { self.i += 1; Ok(()) } else { Err(format!("expected '{}' at {}", c as char, self.i)) }
    }
    fn value(&mut self) -> Result<J, String> {
        self.ws();
        match self.s.get(self.i).copied() {
            None => Err("unexpected end".into()),
            Some(b'n') => { self.lit("null")?; Ok(J::Null) }
            Some(b't') => { self.lit("true")?; Ok(J::Bool(true)) }
            Some(b'f') => { self.lit("false")?; Ok(J::Bool(false)) }
            Some(b'"') => Ok(J::Str(self.string()?)),
            Some(b'[') => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b']') { self.i += 1; return Ok(J::Arr(v)); }
                loop {
                    v.push(self.value()?);
                    self.ws();
                    match self.s.get(self.i) { Some(b',') => self.i += 1, Some(b']') => { self.i += 1; break; } _ => return Err(format!("bad array at {}", self.i)) }
                }
                Ok(J::Arr(v))
            }
            Some(b'{') => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b'}') { self.i += 1; return Ok(J::Obj(v)); }
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.eat(b':')?;
                    v.push((k, self.value()?));
                    self.ws();
                    match self.s.get(self.i) { Some(b',') => self.i += 1, Some(b'}') => { self.i += 1; break; } _ => return Err(format!("bad object at {}", self.i)) }
                }
                Ok(J::Obj(v))
            }
            Some(_) => {
                let st = self.i;
                while self.i < self.s.len() && b"+-0123456789.eE".contains(&self.s[self.i]) { self.i += 1; }
                std::str::from_utf8(&self.s[st..self.i]).unwrap().parse::<f64>().map(J::Num).map_err(|e| format!("bad number at {}: {}", st, e))
            }
        }
    }
    fn lit(&mut self, w: &str) -> Result<(), String> {
        if self.s[self.i..].starts_with(w.as_bytes()) { self.i += w.len(); Ok(()) } else { Err(format!("bad literal at {}", self.i)) }
    }
    fn string(&mut self) -> Result<String, String> {
        if self.s.get(self.i) != Some(&b'"') { return Err(format!("expected a string at {}", self.i)); }
        self.i += 1;
        let st = self.i;
        while self.i < self.s.len() && self.s[self.i] != b'"' { self.i += if self.s[self.i] == b'\\' { 2 } else { 1 }; }
        if self.i >= self.s.len() { return Err("unterminated string".into()); }
        let r = String::from_utf8_lossy(&self.s[st..self.i]).into_owned();
        self.i += 1;
        Ok(r)
    }
}
fn show(j: &J, ind: usize, out: &mut String) {
    let pad = "  ".repeat(ind);
    match j {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(&b.to_string()),
        J::Num(n) => out.push_str(&format!("{}", n)),
        J::Str(s) => out.push_str(&format!("\"{}\"", s)),
        J::Arr(v) if v.is_empty() => out.push_str("[]"),
        J::Arr(v) => {
            out.push_str("[\n");
            for (i, x) in v.iter().enumerate() {
                out.push_str(&pad); out.push_str("  ");
                show(x, ind + 1, out);
                out.push_str(if i + 1 < v.len() { ",\n" } else { "\n" });
            }
            out.push_str(&pad); out.push(']');
        }
        J::Obj(v) if v.is_empty() => out.push_str("{}"),
        J::Obj(v) => {
            out.push_str("{\n");
            for (i, (k, x)) in v.iter().enumerate() {
                out.push_str(&format!("{}  \"{}\": ", pad, k));
                show(x, ind + 1, out);
                out.push_str(if i + 1 < v.len() { ",\n" } else { "\n" });
            }
            out.push_str(&pad); out.push('}');
        }
    }
}
fn depth(j: &J) -> usize {
    match j { J::Arr(v) => 1 + v.iter().map(depth).max().unwrap_or(0), J::Obj(v) => 1 + v.iter().map(|(_, x)| depth(x)).max().unwrap_or(0), _ => 0 }
}
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut p = P { s: text.as_bytes(), i: 0 };
    match p.value() {
        Ok(j) => {
            let mut out = String::new();
            show(&j, 0, &mut out);
            println!("{}", out);
            eprintln!("depth {}", depth(&j));
        }
        Err(e) => { eprintln!("json: {}", e); std::process::exit(1); }
    }
}
