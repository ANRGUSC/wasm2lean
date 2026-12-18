// @export vm_run(ptr:24,u24,i32)
int vm_run(const unsigned char *code, int n, int x) {
  int st[8]; int sp = 0; st[0] = x;
  for (int pc = 0; pc < n; pc++) {
    unsigned char op = code[pc] & 7;
    switch (op) {
      case 0: if (sp < 7) { st[sp + 1] = st[sp]; sp++; } break;
      case 1: if (sp > 0) { st[sp - 1] += st[sp]; sp--; } break;
      case 2: if (sp > 0) { st[sp - 1] *= st[sp]; sp--; } break;
      case 3: st[sp] = -st[sp]; break;
      case 4: st[sp] ^= code[pc] >> 3; break;
      case 5: if (sp > 0) { int t = st[sp]; st[sp] = st[sp - 1]; st[sp - 1] = t; } break;
      case 6: st[sp] += pc; break;
      default: if (st[sp] & 1) pc++; break;
    }
  }
  return st[sp] + sp;
}
