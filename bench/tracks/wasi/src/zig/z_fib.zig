// Fibonacci numbers with 128-bit integers; a bad argument gives exit code 2
const std = @import("std");
pub fn main() !u8 {
    var gpa = std.heap.GeneralPurposeAllocator(.{}){};
    const alloc = gpa.allocator();
    const args = try std.process.argsAlloc(alloc);
    defer std.process.argsFree(alloc, args);
    const out = std.io.getStdOut().writer();
    var n: u32 = 30;
    if (args.len > 1) {
        n = std.fmt.parseInt(u32, args[1], 10) catch {
            try std.io.getStdErr().writer().print("not a number: {s}\n", .{args[1]});
            return 2;
        };
    }
    if (n > 180) {
        try std.io.getStdErr().writer().print("too large: {d}\n", .{n});
        return 3;
    }
    var a: u128 = 0;
    var b: u128 = 1;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        const c = a + b;
        a = b;
        b = c;
        if (i % 20 == 19) try out.print("fib({d}) = {d}\n", .{ i + 1, a });
    }
    try out.print("fib({d}) = {d} = 0x{x}\n", .{ n, a, a });
    return 0;
}
