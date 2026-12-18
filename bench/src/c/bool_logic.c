// @export in_range(i32,i32,i32)
// @export is_alnum(u200)
// @export leap_year(u3000)
// @export tri_valid(u50,u50,u50)
int in_range(int x, int lo, int hi) { return x >= lo && x <= hi; }
int is_alnum(int c) { return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
int leap_year(int y) { return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0; }
int tri_valid(int a, int b, int c) { return a > 0 && b > 0 && c > 0 && a + b > c && a + c > b && b + c > a; }
