// errors as values: a small expression evaluator with its own error type and `?`
use std::fmt;

#[derive(Debug, PartialEq)]
enum EvalError { DivZero, Overflow, BadToken(u8), Stack }

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            EvalError::DivZero => write!(f, "division by zero"),
            EvalError::Overflow => write!(f, "overflow"),
            EvalError::BadToken(t) => write!(f, "bad token {}", t),
            EvalError::Stack => write!(f, "stack"),
        }
    }
}
impl std::error::Error for EvalError {}

// reverse Polish notation over bytes: digits push, + - * / pop two
fn eval(prog: &[u8]) -> Result<i32, EvalError> {
    let mut st: Vec<i32> = Vec::new();
    for &t in prog {
        match t {
            b'0'..=b'9' => st.push((t - b'0') as i32),
            b'+' | b'-' | b'*' | b'/' => {
                let b = st.pop().ok_or(EvalError::Stack)?;
                let a = st.pop().ok_or(EvalError::Stack)?;
                st.push(match t {
                    b'+' => a.checked_add(b).ok_or(EvalError::Overflow)?,
                    b'-' => a.checked_sub(b).ok_or(EvalError::Overflow)?,
                    b'*' => a.checked_mul(b).ok_or(EvalError::Overflow)?,
                    _ => if b == 0 { return Err(EvalError::DivZero) } else { a / b },
                });
            }
            b' ' => {}
            other => return Err(EvalError::BadToken(other)),
        }
    }
    st.pop().ok_or(EvalError::Stack)
}

fn program(seed: u32, n: u32) -> Vec<u8> {
    const T: &[u8] = b"0123456789+-*/ 99++**";
    let mut s = seed | 1;
    (0..n).map(|_| { s ^= s << 13; s ^= s >> 17; s ^= s << 5; T[s as usize % T.len()] }).collect()
}

// @export eval_random(i32,u24)
#[no_mangle]
pub extern "C" fn eval_random(seed: u32, n: u32) -> i32 {
    match eval(&program(seed, n)) { Ok(v) => v, Err(e) => -1000 - e.to_string().len() as i32 }
}

// @export eval_caller(str:16)
#[no_mangle]
pub unsafe extern "C" fn eval_caller(p: *const u8) -> i32 {
    let mut n = 0;
    while *p.add(n) != 0 { n += 1; }
    match eval(std::slice::from_raw_parts(p, n)) { Ok(v) => v, Err(EvalError::BadToken(t)) => -(t as i32), Err(_) => -1 }
}

fn boxed(seed: u32, n: u32) -> Result<i32, Box<dyn std::error::Error>> {
    let v = eval(&program(seed, n))?;
    let s = format!("{}", v);
    Ok(s.parse::<i16>()? as i32)
}

// @export boxed_error(i32,u20)
#[no_mangle]
pub extern "C" fn boxed_error(seed: u32, n: u32) -> i32 {
    match boxed(seed, n) { Ok(v) => v, Err(e) => -(e.to_string().len() as i32) }
}

// @export unwrap_eval(i32,u10)
#[no_mangle]
pub extern "C" fn unwrap_eval(seed: u32, n: u32) -> i32 { eval(&program(seed, n)).unwrap() }

// @export collect_results(i32,u6)
#[no_mangle]
pub extern "C" fn collect_results(seed: u32, k: u32) -> i32 {
    let all: Result<Vec<i32>, EvalError> = (0..k).map(|i| eval(&program(seed.wrapping_add(i), 3))).collect();
    match all { Ok(v) => v.iter().sum(), Err(EvalError::Stack) => -1, Err(_) => -2 }
}

// @export option_chain(i32,i32)
#[no_mangle]
pub extern "C" fn option_chain(a: i32, b: i32) -> i32 {
    a.checked_mul(b).and_then(|p| p.checked_add(a)).filter(|v| v % 2 == 0).map(|v| v / 2).unwrap_or_else(|| a ^ b)
}
