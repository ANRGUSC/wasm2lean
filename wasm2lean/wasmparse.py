"""WebAssembly binary parser (untrusted front end of the lifter).

The AST it builds is printed as a Lean literal; Lean's own decoder then has to
reproduce exactly that literal from the bytes (`decode bytes = some module`,
checked by the kernel), so mistakes here cannot produce a wrong certificate.
"""
from dataclasses import dataclass, field

VALTYPES = {0x7F: 'i32', 0x7E: 'i64', 0x7D: 'f32', 0x7C: 'f64',
            0x7B: 'v128', 0x70: 'funcref', 0x6F: 'externref'}
RELOPS = ['eq', 'ne', 'ltS', 'ltU', 'gtS', 'gtU', 'leS', 'leU', 'geS', 'geU']
BINOPS = ['add', 'sub', 'mul', 'divS', 'divU', 'remS', 'remU', 'and', 'or', 'xor',
          'shl', 'shrS', 'shrU', 'rotl', 'rotr']
UNOPS = ['clz', 'ctz', 'popcnt']
LOADOPS = ['i32', 'i64', 'f32', 'f64', 'i32_8s', 'i32_8u', 'i32_16s', 'i32_16u',
           'i64_8s', 'i64_8u', 'i64_16s', 'i64_16u', 'i64_32s', 'i64_32u']
STOREOPS = ['i32', 'i64', 'f32', 'f64', 'i32_8', 'i32_16', 'i64_8', 'i64_16', 'i64_32']
CVTOPS = ['i32ReinterpretF32', 'i64ReinterpretF64', 'f32ReinterpretI32', 'f64ReinterpretI64']


class ParseError(Exception):
    pass


class R:
    def __init__(self, data, pos=0, end=None):
        self.d = data
        self.p = pos
        self.end = len(data) if end is None else end

    def eof(self):
        return self.p >= self.end

    def byte(self):
        if self.p >= self.end:
            raise ParseError('unexpected end')
        b = self.d[self.p]
        self.p += 1
        return b

    def peek(self):
        if self.p >= self.end:
            raise ParseError('unexpected end')
        return self.d[self.p]

    def u(self, maxbytes=5):
        res = 0
        shift = 0
        for _ in range(maxbytes):
            b = self.byte()
            res |= (b & 0x7F) << shift
            shift += 7
            if b < 128:
                return res
        raise ParseError('LEB too long')

    def s(self, maxbytes):
        res = 0
        shift = 0
        for _ in range(maxbytes):
            b = self.byte()
            res |= (b & 0x7F) << shift
            shift += 7
            if b < 128:
                if b & 0x40:
                    res -= 1 << shift
                return res
        raise ParseError('LEB too long')

    def take(self, n):
        if self.p + n > self.end:
            raise ParseError('unexpected end')
        b = self.d[self.p:self.p + n]
        self.p += n
        return b

    def sub(self, n):
        if self.p + n > self.end:
            raise ParseError('unexpected end')
        r = R(self.d, self.p, self.p + n)
        self.p += n
        return r

    def vec(self, f):
        n = self.u()
        return [f(self) for _ in range(n)]

    def name(self):
        return bytes(self.take(self.u()))


def valtype(r):
    b = r.byte()
    if b not in VALTYPES:
        raise ParseError('bad valtype %#x' % b)
    return VALTYPES[b]


def blocktype(r):
    b = r.peek()
    if b == 0x40:
        r.byte()
        return ('empty',)
    if b in VALTYPES:
        r.byte()
        return ('val', VALTYPES[b])
    v = r.s(5)
    if v < 0:
        raise ParseError('bad blocktype')
    return ('idx', v)


def memarg(r):
    a = r.u()
    if a >= 64: raise ParseError('memory access with an index of a memory')     # as `Decode.memarg`
    return a, r.u()


def plain(op, r):
    if op == 0x00: return ('unreachable',)
    if op == 0x01: return ('nop',)
    if op == 0x0C: return ('br', r.u())
    if op == 0x0D: return ('br_if', r.u())
    if op == 0x0E:
        ls = r.vec(lambda q: q.u())
        return ('br_table', ls, r.u())
    if op == 0x0F: return ('return',)
    if op == 0x10: return ('call', r.u())
    if op == 0x11:
        t = r.u(); tb = r.u()
        return ('call_indirect', t, tb)
    if op == 0x12: return ('other', 0x12, 0, [r.u()])
    if op == 0x13:
        t = r.u(); tb = r.u()
        return ('other', 0x13, 0, [t, tb])
    if op == 0x1A: return ('drop',)
    if op == 0x1B: return ('select',)
    if op == 0x1C:
        ts = r.vec(valtype)
        if len(ts) != 1:
            raise ParseError('select with other than one result type')
        return ('select', ts[0])
    if op == 0x20: return ('local.get', r.u())
    if op == 0x21: return ('local.set', r.u())
    if op == 0x22: return ('local.tee', r.u())
    if op == 0x23: return ('global.get', r.u())
    if op == 0x24: return ('global.set', r.u())
    if op in (0x25, 0x26): return ('other', op, 0, [r.u()])
    if 0x28 <= op <= 0x35:
        a, o = memarg(r)
        return ('load', LOADOPS[op - 0x28], a, o)
    if 0x36 <= op <= 0x3E:
        a, o = memarg(r)
        return ('store', STOREOPS[op - 0x36], a, o)
    if op == 0x3F:
        if r.byte() != 0: raise ParseError('memory.size memidx')
        return ('memory.size',)
    if op == 0x40:
        if r.byte() != 0: raise ParseError('memory.grow memidx')
        return ('memory.grow',)
    if op == 0x41: return ('i32.const', r.s(5) & 0xFFFFFFFF)
    if op == 0x42: return ('i64.const', r.s(10) & 0xFFFFFFFFFFFFFFFF)
    if op == 0x43: return ('f32.const', int.from_bytes(r.take(4), 'little'))
    if op == 0x44: return ('f64.const', int.from_bytes(r.take(8), 'little'))
    if op == 0x45: return ('ieqz', 'w32')
    if 0x46 <= op <= 0x4F: return ('irelop', 'w32', RELOPS[op - 0x46])
    if op == 0x50: return ('ieqz', 'w64')
    if 0x51 <= op <= 0x5A: return ('irelop', 'w64', RELOPS[op - 0x51])
    if 0x5B <= op <= 0x66: return ('fnum', op)
    if 0x67 <= op <= 0x69: return ('iunop', 'w32', UNOPS[op - 0x67])
    if 0x6A <= op <= 0x78: return ('ibinop', 'w32', BINOPS[op - 0x6A])
    if 0x79 <= op <= 0x7B: return ('iunop', 'w64', UNOPS[op - 0x79])
    if 0x7C <= op <= 0x8A: return ('ibinop', 'w64', BINOPS[op - 0x7C])
    if 0x8B <= op <= 0xA6: return ('fnum', op)
    if op == 0xA7: return ('cvt', 'wrapI64')
    if 0xA8 <= op <= 0xAB: return ('fnum', op)
    if op == 0xAC: return ('cvt', 'extendI32S')
    if op == 0xAD: return ('cvt', 'extendI32U')
    if 0xAE <= op <= 0xBB: return ('fnum', op)
    if 0xBC <= op <= 0xBF: return ('cvt', CVTOPS[op - 0xBC])
    if op == 0xC0: return ('iunop', 'w32', 'ext8s')
    if op == 0xC1: return ('iunop', 'w32', 'ext16s')
    if op == 0xC2: return ('iunop', 'w64', 'ext8s')
    if op == 0xC3: return ('iunop', 'w64', 'ext16s')
    if op == 0xC4: return ('iunop', 'w64', 'ext32s')
    if op == 0xD0: return ('other', 0xD0, 0, [r.byte()])
    if op == 0xD1: return ('other', 0xD1, 0, [])
    if op == 0xD2: return ('other', 0xD2, 0, [r.u()])
    if op == 0xFC:
        sub = r.u()
        if sub < 8: return ('other', 0xFC, sub, [])
        if sub == 8:
            d = r.u()
            if r.byte() != 0: raise ParseError('memory.init memidx')
            return ('other', 0xFC, 8, [d])
        if sub == 9: return ('other', 0xFC, 9, [r.u()])
        if sub == 10:
            if r.byte() != 0 or r.byte() != 0: raise ParseError('memory.copy memidx')
            return ('memory.copy',)
        if sub == 11:
            if r.byte() != 0: raise ParseError('memory.fill memidx')
            return ('memory.fill',)
        if sub in (12, 14):
            a = r.u(); b = r.u()
            return ('other', 0xFC, sub, [a, b])
        if sub in (13, 15, 16, 17): return ('other', 0xFC, sub, [r.u()])
    if op == 0xFD:      # SIMD: semantics in simd.py; the relaxed instructions (sub >= 256) have none
        sub = r.u()
        if sub < 12 or sub in (92, 93):
            a, o = memarg(r)
            return ('other', 0xFD, sub, [a, o])
        if sub in (12, 13): return ('other', 0xFD, sub, list(r.take(16)))
        if 21 <= sub <= 34: return ('other', 0xFD, sub, [r.byte()])
        if 84 <= sub <= 91:
            a, o = memarg(r); l = r.byte()
            return ('other', 0xFD, sub, [a, o, l])
        return ('other', 0xFD, sub, [])
    if op == 0xFE:      # threads: decoded, no semantics
        sub = r.u()
        if sub == 3: return ('other', 0xFE, 3, [r.byte()])
        a, o = memarg(r)
        return ('other', 0xFE, sub, [a, o])
    raise ParseError('unsupported opcode %#x' % op)


def instrs_sp(r):
    """returns (list, terminator, spans).  `spans` is parallel to the list and records
    where each instruction sits in the file (the decode certificate is cut along it):
      plain instruction   (start, end)
      block / loop        (start, end, end of block type, spans of the body)
      if                  (start, end, end of block type, spans of then, spans of else or None)"""
    out = []
    sp = []
    while True:
        a = r.p
        op = r.byte()
        if op == 0x0B or op == 0x05:
            return out, op, sp
        if op in (0x02, 0x03):
            bt = blocktype(r)
            be = r.p
            body, t, bsp = instrs_sp(r)
            if t != 0x0B: raise ParseError('else in block')
            out.append(('block' if op == 0x02 else 'loop', bt, body))
            sp.append((a, r.p, be, bsp))
        elif op == 0x04:
            bt = blocktype(r)
            be = r.p
            thn, t, tsp = instrs_sp(r)
            els = []
            esp = None
            if t == 0x05:
                els, t2, esp = instrs_sp(r)
                if t2 != 0x0B: raise ParseError('bad if')
            out.append(('if', bt, thn, els))
            sp.append((a, r.p, be, tsp, esp))
        else:
            out.append(plain(op, r))
            sp.append((a, r.p))


def instrs(r):
    """returns (list, terminator)"""
    out, t, _ = instrs_sp(r)
    return out, t


def expr(r):
    is_, t = instrs(r)
    if t != 0x0B: raise ParseError('bad expr')
    return is_


def limits(r):
    f = r.byte()
    if f == 0: return (r.u(), None)
    if f == 1:
        a = r.u(); b = r.u()
        return (a, b)
    raise ParseError('unsupported limits flag %d' % f)


@dataclass
class Module:
    types: list = field(default_factory=list)       # (params, results)
    imports: list = field(default_factory=list)     # (module, name, desc)
    funcs: list = field(default_factory=list)       # (typeidx, locals, body)
    tables: list = field(default_factory=list)      # (reftype, limits)
    mems: list = field(default_factory=list)
    globals: list = field(default_factory=list)     # (type, mutable, init)
    exports: list = field(default_factory=list)     # (name, kind, idx)
    start: object = None
    elems: list = field(default_factory=list)       # (mode, funcs)
    elem_types: list = field(default_factory=list)  # 'funcref' or 'externref', one per segment
    datas: list = field(default_factory=list)       # (mode, bytes)
    data_count: object = None
    func_names: dict = field(default_factory=dict)  # from the name section (informational)
    layout: dict = field(default_factory=dict)      # where things sit in the file (see parse)

    @property
    def imported_func_types(self):
        return [d[1] for (_, _, d) in self.imports if d[0] == 'func']

    @property
    def imported_global_types(self):
        return [d[1] for (_, _, d) in self.imports if d[0] == 'global']

    @property
    def n_imported_funcs(self):
        return len(self.imported_func_types)

    @property
    def global_types(self):
        return self.imported_global_types + [g[0] for g in self.globals]

    @property
    def table_types(self):
        return [d[1] for (_, _, d) in self.imports if d[0] == 'table'] + [t[0] for t in self.tables]

    def func_type(self, f):
        imp = self.imported_func_types
        if f < len(imp):
            return self.types[imp[f]]
        return self.types[self.funcs[f - len(imp)][0]]


def elem_expr(r):
    e = expr(r)
    if len(e) == 1 and e[0][0] == 'other' and e[0][1] == 0xD2:
        return e[0][3][0]
    if len(e) == 1 and e[0][0] == 'other' and e[0][1] == 0xD0:
        return None
    raise ParseError('unsupported element expression')


def vec_sp(q, f):
    """a vector with the position after its count and the span of every item"""
    n = q.u()
    ce = q.p
    items, spans = [], []
    for _ in range(n):
        a = q.p
        items.append(f(q))
        spans.append((a, q.p))
    return items, ce, spans


def parse(data: bytes) -> Module:
    """Parse a module.  Besides the AST, `m.layout` records the byte layout, from which
    the lifter cuts the decode certificate into pieces:
      layout['sections']  one dict per section, in file order:
          id, start (the id byte), body (first byte after the size), end;
          custom sections: name (bytes), name_end;
          vector sections: count_end, items [(start, end)];
          data: 'data' [dict(flag, flag_end, mi_end, expr_end, len_end)] per segment;
          elements: 'elem' [dict(flag, flag_end, expr_end, count_end) or None] per segment
      layout['codes']     per function: start, body, locals_end, end, decls [(n, type)],
                          spans (see instrs_sp)"""
    if data[:8] != b'\x00asm\x01\x00\x00\x00':
        raise ParseError('bad magic/version')
    r = R(data, 8)
    m = Module()
    lay = m.layout = {'sections': [], 'codes': []}
    func_tys = []
    codes = []
    while not r.eof():
        start = r.p
        sid = r.byte()
        size = r.u()
        s = r.sub(size)
        sec = {'id': sid, 'start': start, 'body': s.p, 'end': s.end}
        lay['sections'].append(sec)
        if sid == 0:
            nm = s.name()
            try:
                nm.decode('utf8')
            except UnicodeDecodeError:
                raise ParseError('custom section name is not UTF-8')
            sec['name'] = nm
            sec['name_end'] = s.p
            try:
                if nm == b'name':
                    while not s.eof():
                        sub = s.byte(); ssz = s.u(); ss = s.sub(ssz)
                        if sub == 1:
                            for _ in range(ss.u()):
                                i = ss.u(); m.func_names[i] = ss.name().decode('utf8', 'replace')
            except ParseError:
                pass
            continue
        if sid == 1:
            def ft(q):
                if q.byte() != 0x60: raise ParseError('bad functype')
                ps = q.vec(valtype); rs = q.vec(valtype)
                return (ps, rs)
            m.types, sec['count_end'], sec['items'] = vec_sp(s, ft)
        elif sid == 2:
            def imp(q):
                mn = q.name(); nm = q.name(); k = q.byte()
                if k == 0: d = ('func', q.u())
                elif k == 1:
                    rt = valtype(q); d = ('table', rt, limits(q))
                elif k == 2: d = ('mem', limits(q))
                elif k == 3:
                    t = valtype(q); d = ('global', t, q.byte() == 1)
                else: raise ParseError('bad import kind')
                return (mn, nm, d)
            m.imports, sec['count_end'], sec['items'] = vec_sp(s, imp)
        elif sid == 3:
            func_tys, sec['count_end'], sec['items'] = vec_sp(s, lambda q: q.u())
        elif sid == 4:
            m.tables, sec['count_end'], sec['items'] = vec_sp(s, lambda q: (valtype(q), limits(q)))
        elif sid == 5:
            m.mems, sec['count_end'], sec['items'] = vec_sp(s, limits)
        elif sid == 6:
            def glob(q):
                t = valtype(q); mu = q.byte() == 1
                return (t, mu, expr(q))
            m.globals, sec['count_end'], sec['items'] = vec_sp(s, glob)
        elif sid == 7:
            m.exports, sec['count_end'], sec['items'] = vec_sp(s, lambda q: (q.name(), q.byte(), q.u()))
        elif sid == 8:
            m.start = s.u()
        elif sid == 9:
            einfo = sec['elem'] = []

            def reftype(q):
                if q.byte() == 0x6F:
                    m.elem_types[-1] = 'externref'

            def elem(q):
                flag = q.u()
                fe = q.p
                m.elem_types.append('funcref')
                if flag == 0:
                    off = expr(q)
                    ee = q.p
                    fs, ce, _ = vec_sp(q, lambda z: z.u())
                    einfo.append(dict(flag=0, flag_end=fe, expr_end=ee, count_end=ce))
                    return (('active', 0, off), fs)
                einfo.append(None)
                if flag in (1, 3):
                    q.byte(); return (('passive',) if flag == 1 else ('declarative',), q.vec(lambda z: z.u()))
                if flag == 2:
                    t = q.u(); off = expr(q); q.byte()
                    return (('active', t, off), q.vec(lambda z: z.u()))
                if flag == 4:
                    off = expr(q); return (('active', 0, off), q.vec(elem_expr))
                if flag in (5, 7):
                    reftype(q); return (('passive',) if flag == 5 else ('declarative',), q.vec(elem_expr))
                if flag == 6:
                    t = q.u(); off = expr(q); reftype(q)
                    return (('active', t, off), q.vec(elem_expr))
                raise ParseError('bad elem flag')
            m.elems, sec['count_end'], sec['items'] = vec_sp(s, elem)
        elif sid == 10:
            def code(q):
                a = q.p
                sz = q.u(); b = q.sub(sz)
                decls = []
                ls = []
                for _ in range(b.u()):
                    n = b.u(); t = valtype(b)
                    decls.append((n, t))
                    if len(ls) + n > 50000: raise ParseError('too many locals')
                    ls.extend([t] * n)
                le = b.p
                body, t, sp = instrs_sp(b)
                if t != 0x0B: raise ParseError('bad expr')
                if not b.eof(): raise ParseError('trailing bytes in code entry')
                lay['codes'].append(dict(start=a, body=b.end - sz, locals_end=le, end=b.end, decls=decls, spans=sp))
                return (ls, body)
            codes, sec['count_end'], sec['items'] = vec_sp(s, code)
        elif sid == 11:
            dinfo = sec['data'] = []

            def dat(q):
                flag = q.u()
                fe = q.p
                if flag == 0:
                    off = expr(q); ee = q.p; n = q.u()
                    dinfo.append(dict(flag=0, flag_end=fe, mi_end=fe, expr_end=ee, len_end=q.p))
                    return (('active', 0, off), bytes(q.take(n)))
                if flag == 1:
                    n = q.u()
                    dinfo.append(dict(flag=1, flag_end=fe, mi_end=fe, expr_end=fe, len_end=q.p))
                    return (('passive',), bytes(q.take(n)))
                if flag == 2:
                    mi = q.u(); me = q.p; off = expr(q); ee = q.p; n = q.u()
                    dinfo.append(dict(flag=2, flag_end=fe, mi_end=me, expr_end=ee, len_end=q.p))
                    return (('active', mi, off), bytes(q.take(n)))
                raise ParseError('bad data flag')
            m.datas, sec['count_end'], sec['items'] = vec_sp(s, dat)
        elif sid == 12:
            m.data_count = s.u()
        else:
            raise ParseError('unsupported section %d' % sid)
        if not s.eof():
            raise ParseError('trailing bytes in section %d' % sid)
    if len(func_tys) != len(codes):
        raise ParseError('function/code count mismatch')
    m.funcs = [(t, ls, body) for t, (ls, body) in zip(func_tys, codes)]
    return m


def strip_custom(data: bytes) -> bytes:
    """the same module without its custom sections (names, debug info, producers)"""
    r = R(data, 8)
    out = bytearray(data[:8])
    while not r.eof():
        start = r.p
        sid = r.byte()
        size = r.u()
        r.take(size)
        if sid != 0:
            out += data[start:r.p]
    return bytes(out)
