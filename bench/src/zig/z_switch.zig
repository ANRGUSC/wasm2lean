// @export weekday_len(u9)
// @export kind(u300)
export fn weekday_len(d: u32) u32 { return switch (d) { 0 => 6, 1 => 6, 2 => 7, 3 => 9, 4 => 8, 5 => 6, 6 => 8, else => 0 }; }
export fn kind(c: u32) u32 { return switch (c) { '0'...'9' => 1, 'a'...'z' => 2, 'A'...'Z' => 3, ' ', '\t', '\n' => 4, else => 0 }; }
