"""The fixed-width vector instructions, mirroring `VOp.ofOther` of lean/Wasm2Lean/Simd.lean.

Untrusted, like the rest of the lifter: a wrong entry gives an equation Lean rejects.

`vector_op(ins)` maps a parsed instruction `('other', 0xFD, sub, immediates)` to one of
    ('const', value) ('splat', shape) ('extract', shape, signed, lane) ('replace', shape, lane)
    ('un', op) ('bin', op) ('bitselect',) ('shift', op) ('test', op)
    ('load', kind, offset) ('loadLane', shape, offset, lane)
    ('store', offset) ('storeLane', shape, offset, lane)
where `op` is the Lean term of the operation; None when it has no semantics.
"""
INT = ('i8x16', 'i16x8', 'i32x4', 'i64x2')
WIDTH = {'i8x16': 8, 'i16x8': 16, 'i32x4': 32, 'i64x2': 64, 'f32x4': 32, 'f64x2': 64}
SCALAR = {'i8x16': 'i32', 'i16x8': 'i32', 'i32x4': 'i32', 'i64x2': 'i64', 'f32x4': 'f32', 'f64x2': 'f64'}
REL = ('eq', 'ne', 'ltS', 'ltU', 'gtS', 'gtU', 'leS', 'leU', 'geS', 'geU')
FREL = ('eq', 'ne', 'lt', 'gt', 'le', 'ge')
FBIN = ('add', 'sub', 'mul', 'div', 'min', 'max')
B = {True: 'true', False: 'false'}


def _table():
    t = {14: ('bin', '.swizzle'), 77: ('un', '.not'), 78: ('bin', '.and'), 79: ('bin', '.andnot'), 80: ('bin', '.or'),
         81: ('bin', '.xor'), 82: ('bitselect',), 83: ('test', '.anyTrue'),
         94: ('un', '.demote'), 95: ('un', '.promote'), 98: ('un', '.popcnt'),
         130: ('bin', '.q15mulr'), 186: ('bin', '.dot')}
    for i, s in enumerate(('i8x16', 'i16x8', 'i32x4', 'i64x2', 'f32x4', 'f64x2')):
        t[15 + i] = ('splat', s)
    for i in range(10):
        for j in range(3):
            t[35 + 10 * j + i] = ('bin', '(.rel .%s .%s)' % (INT[j], REL[i]))
    for i in range(6):
        for j, w in enumerate(('w32', 'w64')):
            t[65 + 6 * j + i] = ('bin', '(.frel .%s .%s)' % (w, FREL[i]))
            t[228 + 12 * j + i] = ('bin', '(.float .%s .%s)' % (w, FBIN[i]))
    for j, s in enumerate(INT):
        b = 96 + 32 * j
        t[b] = ('un', '(.abs .%s)' % s); t[b + 1] = ('un', '(.neg .%s)' % s)
        t[b + 3] = ('test', '(.allTrue .%s)' % s); t[b + 4] = ('test', '(.bitmask .%s)' % s)
        t[b + 11] = ('shift', '(.shl .%s)' % s)
        t[b + 12] = ('shift', '(.shr .%s true)' % s); t[b + 13] = ('shift', '(.shr .%s false)' % s)
        t[b + 14] = ('bin', '(.add .%s)' % s); t[b + 17] = ('bin', '(.sub .%s)' % s)
        if j: t[b + 21] = ('bin', '(.mul .%s)' % s)
        for k, sg in enumerate((True, False)):
            if j < 2:
                t[b + 5 + k] = ('bin', '(.narrow .%s %s)' % (s, B[sg]))
                t[b + 15 + k] = ('bin', '(.addSat .%s %s)' % (s, B[sg]))
                t[b + 18 + k] = ('bin', '(.subSat .%s %s)' % (s, B[sg]))
            if j < 3:
                t[b + 22 + k] = ('bin', '(.min .%s %s)' % (s, B[sg]))
                t[b + 24 + k] = ('bin', '(.max .%s %s)' % (s, B[sg]))
            if j:
                for h, hi in enumerate((False, True)):
                    t[b + 7 + 2 * k + h] = ('un', '(.extend .%s %s %s)' % (s, B[hi], B[sg]))
                    t[b + 28 + 2 * k + h] = ('bin', '(.extmul .%s %s %s)' % (s, B[hi], B[sg]))
        if j < 2: t[b + 27] = ('bin', '(.avgr .%s)' % s)
    for i, o in enumerate(('eq', 'ne', 'ltS', 'gtS', 'leS', 'geS')):
        t[214 + i] = ('bin', '(.rel .i64x2 .%s)' % o)
    for k, sg in enumerate((True, False)):
        t[124 + k] = ('un', '(.extadd .i16x8 %s)' % B[sg]); t[126 + k] = ('un', '(.extadd .i32x4 %s)' % B[sg])
        t[248 + k] = ('un', '(.truncSat .w32 %s)' % B[sg]); t[250 + k] = ('un', '(.convert .w32 %s)' % B[sg])
        t[252 + k] = ('un', '(.truncSat .w64 %s)' % B[sg]); t[254 + k] = ('un', '(.convert .w64 %s)' % B[sg])
    for sub, w, o in ((103, 32, 'ceil'), (104, 32, 'floor'), (105, 32, 'trunc'), (106, 32, 'nearest'),
                      (116, 64, 'ceil'), (117, 64, 'floor'), (122, 64, 'trunc'), (148, 64, 'nearest'),
                      (224, 32, 'abs'), (225, 32, 'neg'), (227, 32, 'sqrt'), (236, 64, 'abs'), (237, 64, 'neg'), (239, 64, 'sqrt')):
        t[sub] = ('un', '(.float .w%d .%s)' % (w, o))
    for sub, w, o in ((234, 32, 'pmin'), (235, 32, 'pmax'), (246, 64, 'pmin'), (247, 64, 'pmax')):
        t[sub] = ('bin', '(.%s .w%d)' % (o, w))
    # i8x16.popcnt, the float roundings and the demotion sit in the integer blocks
    return t


SIMPLE = _table()
LANE = {21: ('extract', 'i8x16', True), 22: ('extract', 'i8x16', False), 23: ('replace', 'i8x16'),
        24: ('extract', 'i16x8', True), 25: ('extract', 'i16x8', False), 26: ('replace', 'i16x8'),
        27: ('extract', 'i32x4', False), 28: ('replace', 'i32x4'), 29: ('extract', 'i64x2', False), 30: ('replace', 'i64x2'),
        31: ('extract', 'f32x4', False), 32: ('replace', 'f32x4'), 33: ('extract', 'f64x2', False), 34: ('replace', 'f64x2')}
LOAD = {0: ('full',), 1: ('extend', 'i16x8', True), 2: ('extend', 'i16x8', False), 3: ('extend', 'i32x4', True),
        4: ('extend', 'i32x4', False), 5: ('extend', 'i64x2', True), 6: ('extend', 'i64x2', False),
        7: ('splat', 'i8x16'), 8: ('splat', 'i16x8'), 9: ('splat', 'i32x4'), 10: ('splat', 'i64x2'),
        92: ('zero', 32), 93: ('zero', 64)}


def vector_op(ins):
    if ins[0] != 'other' or ins[1] != 0xFD:
        return None
    sub, imms = ins[2], ins[3]
    if not imms:
        return SIMPLE.get(sub)
    if len(imms) == 1:
        o = LANE.get(sub)
        return o + (imms[0],) if o and imms[0] < 128 // WIDTH[o[1]] else None
    if len(imms) == 2:
        if sub == 11:
            return ('store', imms[1])
        return ('load', LOAD[sub], imms[1]) if sub in LOAD else None
    if len(imms) == 3:
        if not 84 <= sub <= 91:
            return None
        s = INT[(sub - 84) % 4]
        if imms[2] >= 128 // WIDTH[s]:
            return None
        return ('loadLane' if sub < 88 else 'storeLane', s, imms[1], imms[2])
    if sub == 12:
        return ('const', int.from_bytes(bytes(imms), 'little'))
    if sub == 13 and len(imms) == 16 and max(imms) < 32:
        return ('bin', '(.shuffle [%s])' % ', '.join(map(str, imms)))
    return None


def writes_memory(ins):
    v = vector_op(ins)
    return v is not None and v[0] in ('store', 'storeLane')
