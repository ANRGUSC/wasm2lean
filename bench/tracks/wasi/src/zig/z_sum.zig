// numbers from standard input, one per line: count, sum, minimum, maximum, sorted median
const std = @import("std");
pub fn main() !u8 {
    var gpa = std.heap.GeneralPurposeAllocator(.{}){};
    const alloc = gpa.allocator();
    const in = std.io.getStdIn().reader();
    const out = std.io.getStdOut().writer();
    var list = std.ArrayList(i64).init(alloc);
    defer list.deinit();
    var buf: [128]u8 = undefined;
    var bad: u8 = 0;
    while (try in.readUntilDelimiterOrEof(&buf, '\n')) |line| {
        const t = std.mem.trim(u8, line, " \r\t");
        if (t.len == 0) continue;
        const v = std.fmt.parseInt(i64, t, 10) catch {
            bad += 1;
            continue;
        };
        try list.append(v);
    }
    if (list.items.len == 0) {
        try out.print("no numbers\n", .{});
        return bad;
    }
    std.mem.sort(i64, list.items, {}, std.sort.asc(i64));
    var sum: i64 = 0;
    for (list.items) |v| sum += v;
    try out.print("{d} numbers, sum {d}, min {d}, max {d}, median {d}\n", .{ list.items.len, sum, list.items[0], list.items[list.items.len - 1], list.items[list.items.len / 2] });
    return bad;
}
