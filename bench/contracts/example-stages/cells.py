#!/usr/bin/env python3
"""Writes cells.h, the tables of cells.c: a map of 192 lines with 512 cells each, made up for this example.

python3 cells.py > cells.h

Eight neighbouring lines look the same, so only 24 pictures of a line are kept (`picture`, one after the other), and `drawn[line]` is the number of
the picture of a line.  A picture takes 520 bytes: the 512 cells and 8 spare ones (250).  The pictures lie there in a mixed order."""


def cell(line, column):
    """what is drawn: a pond in lines 96 to 103, hedges at the start of every 64 columns, longer the further down, and meadows by column"""
    band = line // 8
    if band == 12 and 40 <= column < 90:
        return 200
    if column % 64 < band:
        return band // 4
    return 10 + column // 128


def tables():
    place = [(7 * band + 3) % 24 for band in range(24)]
    picture = [250] * (24 * 520)
    for band in range(24):
        for column in range(512):
            picture[520 * place[band] + column] = cell(8 * band, column)
    return [place[line // 8] for line in range(192)], picture


def rows(name, xs):
    return 'TABLE unsigned char %s[%d] = {\n' % (name, len(xs)) + ''.join('  ' + ', '.join(map(str, xs[i:i + 32])) + ',\n' for i in range(0, len(xs), 32)) + '};\n'


if __name__ == '__main__':
    drawn, picture = tables()
    print('/* written by cells.py */')
    print(rows('drawn', drawn) + rows('picture', picture), end='')
