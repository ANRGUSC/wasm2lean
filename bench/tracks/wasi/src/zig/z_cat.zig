// cat with a count of lines on standard error
const std = @import("std");
pub fn main() !void {
    const in = std.io.getStdIn().reader();
    const out = std.io.getStdOut().writer();
    var buf: [61]u8 = undefined;
    var lines: usize = 0;
    var bytes: usize = 0;
    while (true) {
        const n = try in.read(&buf);
        if (n == 0) break;
        for (buf[0..n]) |c| {
            if (c == '\n') lines += 1;
        }
        bytes += n;
        try out.writeAll(buf[0..n]);
    }
    try std.io.getStdErr().writer().print("{d} lines, {d} bytes\n", .{ lines, bytes });
}
