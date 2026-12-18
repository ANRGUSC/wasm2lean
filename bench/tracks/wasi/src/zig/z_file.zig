// create a file, write to it, read it back
const std = @import("std");
pub fn main() !void {
    const out = std.io.getStdOut().writer();
    const cwd = std.fs.cwd();
    {
        const f = try cwd.createFile("zig.txt", .{});
        defer f.close();
        var i: u32 = 0;
        while (i < 4) : (i += 1) {
            try f.writer().print("row {d}: {d}\n", .{ i, i * i * i });
        }
    }
    const f = try cwd.openFile("zig.txt", .{});
    defer f.close();
    var buf: [256]u8 = undefined;
    const n = try f.readAll(&buf);
    try out.print("read {d} bytes back:\n{s}", .{ n, buf[0..n] });
    const st = try f.stat();
    try out.print("size by stat: {d}\n", .{st.size});
    if (cwd.openFile("absent.txt", .{})) |g| {
        g.close();
        try out.print("absent.txt exists\n", .{});
    } else |err| {
        try out.print("absent.txt: {s}\n", .{@errorName(err)});
    }
}
