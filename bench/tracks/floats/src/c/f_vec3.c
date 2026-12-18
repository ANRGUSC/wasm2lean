// @export v3_dot(f32s:3,f32s:3)
// @export v3_cross(f32s:3,f32s:3,f32s:3)
// @export v3_len(f32s:3)
// @export v3_normalize(f32s:3)
// @export v3_scale_add(f32s:3,f32s:3,fr:-2:2)
typedef struct { float x, y, z; } v3;
float v3_dot(const v3 *a, const v3 *b) { return a->x * b->x + a->y * b->y + a->z * b->z; }
void v3_cross(v3 *o, const v3 *a, const v3 *b) {
  float x = a->y * b->z - a->z * b->y, y = a->z * b->x - a->x * b->z, z = a->x * b->y - a->y * b->x;
  o->x = x; o->y = y; o->z = z;
}
float v3_len(const v3 *a) { return __builtin_sqrtf(v3_dot(a, a)); }
int v3_normalize(v3 *a) { float l = v3_len(a); if (l == 0.0f) return 0; a->x /= l; a->y /= l; a->z /= l; return 1; }
void v3_scale_add(v3 *a, const v3 *b, float s) { a->x += s * b->x; a->y += s * b->y; a->z += s * b->z; }
