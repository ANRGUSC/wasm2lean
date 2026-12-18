// @export days_in_month(u14,u3)
// @export classify(u12)
// @export opcode_len(u20)
int days_in_month(int m, int leap) { switch (m) { case 1: case 3: case 5: case 7: case 8: case 10: case 12: return 31; case 4: case 6: case 9: case 11: return 30; case 2: return leap ? 29 : 28; default: return -1; } }
int classify(int x) { switch (x) { case 0: return 100; case 1: return 7; case 2: return 42; case 3: return 13; case 4: return 99; case 5: return 1000; case 6: return -5; case 7: return 77; case 8: return 3; default: return 0; } }
int opcode_len(int op) { int n = 1; switch (op) { case 0: case 1: break; case 2: case 3: case 4: n += 1; break; case 5: n += 2; /* fallthrough */ case 6: n += 4; break; case 7: n = 9; break; default: n = 0; } return n; }
