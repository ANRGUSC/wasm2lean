// hello: arguments, through the standard library of Zig
const std = @import("std");
pub fn main() !void {
    var gpa = std.heap.GeneralPurposeAllocator(.{}){};
    const alloc = gpa.allocator();
    const args = try std.process.argsAlloc(alloc);
    defer std.process.argsFree(alloc, args);
    const out = std.io.getStdOut().writer();
    try out.print("hello, wasi (from Zig)\n", .{});
    try out.print("{d} argument(s)\n", .{args.len - 1});
    for (args[1..], 1..) |a, i| {
        try out.print("  [{d}] \"{s}\" ({d} bytes)\n", .{ i, a, a.len });
    }
}
