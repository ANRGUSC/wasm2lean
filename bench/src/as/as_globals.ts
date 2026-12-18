// @export bump(i32)
// @export total()
// @export accumulate(u20)
// @export toggle()
let counter: i32 = 5;
let acc: i64 = 0;
let flag: bool = false;
export function bump(n: i32): i32 { counter += n; return counter; }
export function total(): i64 { return acc + counter; }
export function accumulate(n: i32): i64 { for (let i = 0; i < n; i++) { acc += <i64>bump(i) * 3; } return acc; }
export function toggle(): i32 { flag = !flag; return flag ? counter : -counter; }
