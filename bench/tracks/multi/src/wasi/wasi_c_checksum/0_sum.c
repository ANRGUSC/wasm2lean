// @build own
/* Adler-32 kept as state of this instance, in its own memory */
static unsigned a = 1, b, count;
__attribute__((export_name("update"))) void update(unsigned byte) { a = (a + (byte & 0xff)) % 65521; b = (b + a) % 65521; count++; }
__attribute__((export_name("value"))) unsigned value(void) { return (b << 16) | a; }
__attribute__((export_name("count"))) unsigned get_count(void) { return count; }
