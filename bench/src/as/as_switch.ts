// @export score(u9)
// @export tokenKind(u130)
export function score(x: i32): i32 { switch (x) { case 0: return 5; case 1: return 50; case 2: return 500; case 3: case 4: return 7; case 5: return -1; default: return x * 2; } }
export function tokenKind(c: i32): i32 { if (c >= 48 && c <= 57) return 1; if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 95) return 2; switch (c) { case 43: case 45: case 42: case 47: return 3; case 40: case 41: return 4; case 32: case 9: case 10: return 0; default: return -1; } }
