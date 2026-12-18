// @export apply(u6,i32,i32)
// @export apply_twice(u3,i32)
typedef int (*binop)(int, int);
static int f_add(int a, int b) { return a + b; }
static int f_sub(int a, int b) { return a - b; }
static int f_mul(int a, int b) { return a * b; }
static int f_and(int a, int b) { return a & b; }
static int f_xor(int a, int b) { return a ^ b; }
static const binop table[5] = { f_add, f_sub, f_mul, f_and, f_xor };
int apply(unsigned op, int a, int b) { return op < 5 ? table[op](a, b) : -1; }
typedef int (*unop)(int);
static int inc(int x) { return x + 1; }
static int dbl(int x) { return x * 2; }
static int neg(int x) { return -x; }
static const unop utab[3] = { inc, dbl, neg };
int apply_twice(unsigned op, int x) { unop f = utab[op % 3]; return f(f(x)); }
