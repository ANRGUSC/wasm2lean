// @export fnv1a(ptr:64,u64)
// @export djb2(str:40)
// @export fnv1a64(ptr:64,u64)
unsigned fnv1a(const unsigned char *p, unsigned n) { unsigned h = 2166136261u; for (unsigned i = 0; i < n; i++) { h ^= p[i]; h *= 16777619u; } return h; }
unsigned djb2(const char *s) { unsigned h = 5381; int c; while ((c = (unsigned char)*s++)) h = ((h << 5) + h) + c; return h; }
unsigned long long fnv1a64(const unsigned char *p, unsigned n) { unsigned long long h = 14695981039346656037ULL; for (unsigned i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ULL; } return h; }
