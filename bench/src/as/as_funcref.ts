// @export apply(u5,i32,i32)
// @export twice(u3,i32)
function fadd(a: i32, b: i32): i32 { return a + b; }
function fsub(a: i32, b: i32): i32 { return a - b; }
function fmul(a: i32, b: i32): i32 { return a * b; }
function pick(op: i32): (a: i32, b: i32) => i32 { if (op == 0) return fadd; if (op == 1) return fsub; return fmul; }
export function apply(op: i32, a: i32, b: i32): i32 { return pick(op)(a, b); }
function inc(x: i32): i32 { return x + 1; }
function sq(x: i32): i32 { return x * x; }
export function twice(op: i32, x: i32): i32 { const f: (x: i32) => i32 = (op & 1) ? inc : sq; return f(f(x)); }
