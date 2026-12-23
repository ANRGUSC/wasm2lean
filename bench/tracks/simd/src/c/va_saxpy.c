// @export saxpy(i32,small:200,ptr:200,u50)
// @export axpyf(f32,f32s:40,f32s:40,u40)
void saxpy(int k, const int *restrict x, int *restrict y, int n) { for (int i = 0; i < n; i++) y[i] += k * x[i]; }
void axpyf(float k, const float *restrict x, float *restrict y, int n) { for (int i = 0; i < n; i++) y[i] += k * x[i]; }
