// @export sparse(i32)
// @export sparse_small(u1100)
// @export grade(u110)
int sparse_small(int x) { switch (x) { case 1: return 11; case 10: return 22; case 100: return 33; case 1000: return 44; case 7: return 55; case 777: return 66; default: return x & 3; } }
int sparse(int x) { return sparse_small(x); }
int grade(int s) { if (s >= 90) return 'A'; else if (s >= 80) return 'B'; else if (s >= 70) return 'C'; else if (s >= 60) return 'D'; return 'F'; }
