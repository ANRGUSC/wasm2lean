#!/usr/bin/env python3
"""Writes bands.h, the tables of bands.c: the band of a 15-bit level code, made up for this example.

python3 tables.py > bands.h

`first` has one entry for every 128 codes: where their stretch begins in `second` (equal stretches are kept once).  `second` has the number of a
record, and a record holds the band in bits 13 to 15 of its last word."""
CALM = [(37, 90), (700, 700), (1023, 1300), (5000, 5119), (9001, 9002), (16384, 16511), (20000, 20777), (24000, 24500)]


def band(code):
    if any(a <= code <= b for a, b in CALM):
        return 4
    return 1 if code % 128 < code // 512 else 2


RECORDS = [6, 2, 4, 1, 2, 5, 4, 2, 1, 4, 2, 1]      # the band of each record; several records have the same one


def tables():
    first, second, seen = [], [], {}
    for h in range(192):
        kinds = []
        for low in range(128):
            b = band(128 * h + low)
            same = [i for i, x in enumerate(RECORDS) if x == b]
            kinds.append(same[(low // 9) % len(same)])
        kinds = tuple(kinds)
        if kinds not in seen:
            seen[kinds] = len(second)
            second += kinds
        first.append(seen[kinds])
    return first, second


def rows(name, ty, xs):
    out = 'static const %s %s[%d] = {\n' % (ty, name, len(xs))
    for i in range(0, len(xs), 24):
        out += '  ' + ', '.join(map(str, xs[i:i + 24])) + ',\n'
    return out + '};\n'


if __name__ == '__main__':
    first, second = tables()
    print('/* written by tables.py */')
    print('struct record { unsigned short tone[4]; unsigned bits; };')
    print('static const struct record records[%d] = {' % len(RECORDS))
    for i, b in enumerate(RECORDS):
        print('  {{%d, %d, %d, %d}, %du},' % (300 + i, 7 * i, 65535 - i, i * i, b << 13 | 0xabc50000 | (i * 577 & 0x1fff)))
    print('};')
    print(rows('second', 'unsigned short', second) + rows('first', 'unsigned short', first), end='')
