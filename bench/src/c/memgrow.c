// @export mem_pages()
// @export grow_by(u3)
// @export grow_and_touch(u2,i32)
int mem_pages(void) { return __builtin_wasm_memory_size(0); }
int grow_by(int n) { int old = __builtin_wasm_memory_grow(0, n); return old * 1000 + (int)__builtin_wasm_memory_size(0); }
int grow_and_touch(int n, int v) { int old = __builtin_wasm_memory_grow(0, n); if (old < 0) return -1; if (n == 0) return 0; int *p = (int *)(unsigned long)(old * 65536 + 16); *p = v; return *p + old; }
