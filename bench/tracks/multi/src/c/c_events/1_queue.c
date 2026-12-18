typedef void (*handler_t)(int);
static handler_t handlers[8];
static int queue[256], head, tail, delivered;
__attribute__((export_name("subscribe"))) void subscribe(int kind, handler_t h) { handlers[kind & 7] = h; }
__attribute__((export_name("post"))) void post(int kind, int payload) {
  if (tail - head >= 128) __builtin_trap();
  queue[(tail++ & 127) * 2] = kind; queue[((tail - 1) & 127) * 2 + 1] = payload;
}
/* deliver until the queue is empty; handlers may post while they run */
__attribute__((export_name("drain"))) int drain(void) {
  while (head != tail) {
    int kind = queue[(head & 127) * 2], payload = queue[(head & 127) * 2 + 1];
    head++;
    if (handlers[kind & 7]) { handlers[kind & 7](payload); delivered++; }
  }
  return delivered;
}
