// @export area(ptr:24)
// @export grow(ptr:24,fr:0:2)
// @export tag_sum(ptr:48,u2)
// @export set_fields(ptr:24,i32,f32,f64)
typedef struct { int id; float w; double h; short tag; unsigned char flag; } rect;
double area(const rect *r) { return (double)r->w * r->h; }
void grow(rect *r, float k) { r->w *= k; r->h = r->h * (double)k + 1.0; r->tag++; }
double tag_sum(const rect *r, int n) { double s = 0.0; for (int i = 0; i < n; i++) s += (r[i].flag & 1) ? r[i].h : (double)r[i].w; return s + (double)r[0].tag; }
void set_fields(rect *r, int id, float w, double h) { r->id = id; r->w = w; r->h = h; r->tag = (short)id; r->flag = w > 0.0f; }
