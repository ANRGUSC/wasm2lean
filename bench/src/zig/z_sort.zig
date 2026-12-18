// @export insertion_sort(ptr:80,u20)
// @export is_sorted(sorted:80,u20)
export fn insertion_sort(p: [*]i32, n: u32) void {
    var i: u32 = 1;
    while (i < n) : (i += 1) {
        const k = p[i];
        var j: u32 = i;
        while (j > 0 and p[j - 1] > k) : (j -= 1) { p[j] = p[j - 1]; }
        p[j] = k;
    }
}
export fn is_sorted(p: [*]const i32, n: u32) u32 { var i: u32 = 1; while (i < n) : (i += 1) { if (p[i - 1] > p[i]) return 0; } return 1; }
