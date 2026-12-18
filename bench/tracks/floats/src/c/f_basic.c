// @export mix32(f32,f32)
// @export mix64(f64,f64)
// @export muladd(f64,f64,f64)
// @export avg3(f32,f32,f32)
// @export ratio(f64,f64)
float mix32(float a, float b) { return (a + b) * (a - b) / (b + 1.5f); }
double mix64(double a, double b) { return a * b - a / (b * b + 1.0) + 0.25; }
double muladd(double a, double b, double c) { return a * b + c; }
float avg3(float a, float b, float c) { return (a + b + c) / 3.0f; }
double ratio(double a, double b) { return (a - b) / (a + b); }
