static unsigned char arena[16384];
static unsigned top;
__attribute__((export_name("alloc"))) void *alloc(unsigned n) {
  n = (n + 7) & ~7u;
  if (top + n > sizeof arena) __builtin_trap();
  void *p = arena + top;
  top += n;
  return p;
}
__attribute__((export_name("reset"))) void reset(void) { top = 0; }
__attribute__((export_name("in_use"))) unsigned in_use(void) { return top; }
