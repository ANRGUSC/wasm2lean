// @export area(small:16)
// @export translate(ptr:16,i32,i32)
const Rect = extern struct { x: i32, y: i32, w: i32, h: i32 };
export fn area(r: *const Rect) i32 { return r.w *% r.h; }
export fn translate(r: *Rect, dx: i32, dy: i32) void { r.x +%= dx; r.y +%= dy; }
