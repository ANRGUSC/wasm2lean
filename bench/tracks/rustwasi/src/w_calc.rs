// a calculator: recursive descent over the arguments, errors as values, one panic on purpose
#[derive(Debug)]
enum Error { Unexpected(char, usize), End, Overflow, TrailingInput(usize) }

struct Parser<'a> { s: &'a [u8], i: usize }

impl<'a> Parser<'a> {
    fn peek(&mut self) -> Option<u8> {
        while self.i < self.s.len() && self.s[self.i] == b' ' { self.i += 1; }
        self.s.get(self.i).copied()
    }
    fn expr(&mut self) -> Result<i64, Error> {
        let mut v = self.term()?;
        loop {
            match self.peek() {
                Some(b'+') => { self.i += 1; v = v.checked_add(self.term()?).ok_or(Error::Overflow)?; }
                Some(b'-') => { self.i += 1; v = v.checked_sub(self.term()?).ok_or(Error::Overflow)?; }
                _ => return Ok(v),
            }
        }
    }
    fn term(&mut self) -> Result<i64, Error> {
        let mut v = self.factor()?;
        loop {
            match self.peek() {
                Some(b'*') => { self.i += 1; v = v.checked_mul(self.factor()?).ok_or(Error::Overflow)?; }
                // division by zero is left to panic
                Some(b'/') => { self.i += 1; v = v / self.factor()?; }
                Some(b'%') => { self.i += 1; let d = self.factor()?; v = v.checked_rem(d).ok_or(Error::Overflow)?; }
                _ => return Ok(v),
            }
        }
    }
    fn factor(&mut self) -> Result<i64, Error> {
        match self.peek() {
            None => Err(Error::End),
            Some(b'(') => {
                self.i += 1;
                let v = self.expr()?;
                match self.peek() { Some(b')') => { self.i += 1; Ok(v) } Some(c) => Err(Error::Unexpected(c as char, self.i)), None => Err(Error::End) }
            }
            Some(b'-') => { self.i += 1; self.factor()?.checked_neg().ok_or(Error::Overflow) }
            Some(c) if c.is_ascii_digit() => {
                let mut v: i64 = 0;
                while let Some(d) = self.s.get(self.i).filter(|d| d.is_ascii_digit()) {
                    v = v.checked_mul(10).and_then(|v| v.checked_add((d - b'0') as i64)).ok_or(Error::Overflow)?;
                    self.i += 1;
                }
                Ok(v)
            }
            Some(c) => Err(Error::Unexpected(c as char, self.i)),
        }
    }
}

fn eval(text: &str) -> Result<i64, Error> {
    let mut p = Parser { s: text.as_bytes(), i: 0 };
    let v = p.expr()?;
    match p.peek() { None => Ok(v), Some(_) => Err(Error::TrailingInput(p.i)) }
}

fn main() {
    let exprs: Vec<String> = std::env::args().skip(1).collect();
    if exprs.is_empty() { eprintln!("usage: w_calc EXPR..."); std::process::exit(2) }
    let mut failed = 0;
    for e in &exprs {
        match eval(e) {
            Ok(v) => println!("{} = {}", e, v),
            Err(err) => { failed += 1; eprintln!("{}: {:?}", e, err) }
        }
    }
    if failed > 0 { std::process::exit(10 + failed) }
}
