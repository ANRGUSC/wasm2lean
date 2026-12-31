#!/usr/bin/env python3
"""The band plan of dial.c: who may use which step of a radio dial, made up for this example.

python3 dial.py header > dial.h        the tables of the program
python3 dial.py plan                   the list `plan` of Dial/Contract.lean

The dial has 98304 steps.  A stretch of the plan begins at a step and lasts until the next one begins; stretches have uneven lengths, from 61 steps on.
The program finds the owner of a step in two tables: `page` gives for every 128 steps the number of a page, a page has 128 cells, and a cell holds the
owner, the transmitter power allowed there and the pitch of its call tone.  Pages with the same cells are kept once."""
import sys
STEPS, OWNERS = 98304, 11


def plan():
    begin, k, out = 0, 0, []
    while begin < STEPS:
        out.append((begin, 0 if k % 9 == 4 else 1 + (k * k + 3 * k) % (OWNERS - 1)))
        begin, k = begin + 61 + (k * 97) % 389, k + 1
    return out


def tables():
    stretches, cells, j = plan(), [], 0
    for step in range(STEPS):
        while j + 1 < len(stretches) and stretches[j + 1][0] <= step:
            j += 1
        cells.append((stretches[j][1], 255 - 20 * stretches[j][1], 40 + 7 * stretches[j][1]))
    pages, page = [], []
    for a in range(0, STEPS, 128):
        p = cells[a:a + 128]
        if p not in pages:
            pages.append(p)
        page.append(pages.index(p))
    return page, pages


def rows(xs, n):
    return ''.join('  ' + ', '.join(xs[i:i + n]) + ',\n' for i in range(0, len(xs), n))


if __name__ == '__main__':
    if sys.argv[1] == 'plan':
        print(rows([f'({a}, {b})' for a, b in plan()], 10), end='')
    else:
        page, pages = tables()
        print('/* written by dial.py */')
        print('static const unsigned short page[%d] = {\n%s};' % (len(page), rows([str(p) for p in page], 24)))
        print('static const struct cell { signed char owner; unsigned char power, pitch; } sheet[%d][128] = {\n%s};' %
              (len(pages), ''.join('{' + ', '.join('{%d, %d, %d}' % c for c in p) + '},\n' for p in pages)))
