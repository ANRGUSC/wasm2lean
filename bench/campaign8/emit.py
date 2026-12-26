"""Lean text for a certificate and for the theorems that follow from it. Untrusted."""
from . import terms as t
from . import search as S
from .step import support


def op(x):
    return '.' + x


def fop(o):
    a = ' '.join('.' + x if isinstance(x, str) else str(bool(x)).lower() for x in o[1:])
    return '(.%s %s)' % (o[0], a) if a else '.' + o[0]


def head(h):
    k = h[0]
    if k in ('f1', 'f2', 'fdom'):
        return '(.%s %s)' % (k, fop(h[1]))
    return '(.%s %s)' % (k, ' '.join('.' + x for x in h[1:])) if len(h) > 1 else '.' + k


def tm(x):
    if x.h == ('nil',):
        return '.nil'
    if x.size > 200000:
        raise S.Fail('a term is too large to write down')
    if not x.kids:
        return '(.leaf %s %d)' % (head(x.h), x.n)
    return '(.node %s %d %s)' % (head(x.h), x.n, ' '.join(tm(k) for k in x.kids))


def tms(l):
    return '[%s]' % ', '.join(map(tm, l))


def types(l):
    return '[%s]' % ', '.join('.' + x for x in l)


class Code:
    """places in the code of one module"""

    def __init__(self, M, lean):
        self.M, self.lean = M, lean

    def at(self, code):
        """`code` is (instruction list, position)"""
        k, *p = self.M.path[id(code[0])]
        return '(codeAt %s %d [%s])' % (self.lean, k, ', '.join(str(x) for x in (*p, code[1])))

    def ctl(self, c):
        if c[0] == 'blk':
            return '.blk %d %s %s' % (c[1], tms(c[2]), self.at(c[3]))
        return '.lp %d %d %s %s %s' % (c[1], c[2], tms(c[3]), self.at(c[4]), self.at(c[5]))

    def frame(self, f):
        return '⟨%s, %s, [%s], %s, %s⟩' % (self.at(f.code), tms(f.stack), ', '.join(map(self.ctl, f.ctls)), tms(f.locals),
                                          types(f.rts))

    def state(self, s):
        return '⟨%s, [%s], %s, %s, %s⟩' % (self.frame(s.fr), ', '.join(map(self.frame, s.up)), tm(s.mem), tms(s.gs), tm(s.w))


def alone(s):
    """the variables that Lean finds by itself: those that are a slot of the state, but not a frame slot"""
    v = S.slots(s if s.mem.h not in S.SPLIT else s._replace(mem=s.w))
    return [x.n for x in v if x.h[0] in t.VARS]


def facts(F):
    return '[%s]' % ', '.join('(%s, %s)' % (tm(x), str(v).lower()) for x, v in F)


def script(p, cuts, pairs):
    k = p[0]
    if k in 'ab':
        return '(.%s %d %s)' % (k, p[1], script(p[2], cuts, pairs))
    if k in ('sa', 'sb'):
        return '(.%s %s %s)' % (k, script(p[1], cuts, pairs), script(p[2], cuts, pairs))
    if k in ('fin', 'abs', 'tr', 'nr'):
        return '.' + k
    if k == 'eq':
        return '(.eq %s %s %s)' % (tm(p[1]), tm(p[2]), script(p[3], cuts, pairs))
    if k == 'tv':
        return '(.tv %s %s)' % (tm(p[1]), script(p[2], cuts, pairs))
    if k == 'cs':
        return '(.cs %s %s %s)' % (tm(p[1]), script(p[2], cuts, pairs), script(p[3], cuts, pairs))
    if k == 'call':
        return '(.call %d %s)' % (pairs[p[1]], script(p[2], cuts, pairs))
    c = cuts[p[1]]
    known = set(alone(c.a) + alone(c.b))
    th = ['(%d, %s)' % (v, tm(x)) for v, x in sorted(p[2].items()) if v not in known]
    return '(.cut %d [%s])' % (c.index, ', '.join(th))


def value(x):
    w = x.h[1]
    return '.i32 %d#32' % x.n if w == 'w32' else '.i64 %d#64' % x.n


def symbol(label):
    return '[%s]' % ', '.join(map(str, label.encode()))


def access(q):
    return '⟨%s, %s, %d, %d⟩' % (tm(q.kids[0]), tm(q.kids[1]), q.n, q.kids[2].n)


def frame_theorem(P, cuts, A, B, name, label):
    """Lean text for a pair of class S3 or S4; `A` is the build with the frame"""
    f, g = P.root
    ca, cb = Code(P.A, A + '.module'), Code(P.B, B + '.module')
    ps, rs = P.A.ftype(f)
    any_ = P.mode == 'any'
    if any_ is False and None in P.ea + P.eb and P.mode == 'init':
        return None
    ia, ib = (tuple(S.constant(T, i) for T, _, i in M.m.globals) for M in (P.A, P.B))
    ea, eb = (P.ga, P.gb) if any_ else (ia, ib)
    if None in ea + eb:
        return None
    sp = P.sp if any_ or P.sp.h[0] == 'con' else ia[P.spi]
    if any_ and not P.K and P.sp.h[0] != 'con':
        return None
    split = [([x for x in c.facts if x[0].h != ('sep',)], [q for q, _ in c.facts if q.h == ('sep',)]) for c in cuts]
    out = ['namespace ' + name, 'def cert : FCert where',
           '  base := { A := %s.module, B := %s.module, priv := %s, ga := %s, gb := %s, min := %d, pairs := [], cuts := [] }' %
           (A, B, str(P.priv).lower(), tms(P.ga), tms(P.gb), P.min),
           '  ea := ' + tms(ea), '  eb := ' + tms(eb), '  sp := ' + tm(sp), '  spi := %d' % P.spi, '  K := %d' % P.K,
           '  lay := [%s]' % ', '.join('(.%s, %d)' % (o, P.K - d) for o, d in P.lay), '  dbg := %s' % str(P.dbg).lower(), '  nr := [%s]' % ', '.join(map(str, support(P.A, P.gone))),
           '  f := %d' % f, '  g := %d' % g, '  script := ' + script(P.pairs[f, g], P.cuts, {}),
           '  cuts := [%s]' % ',\n    '.join('(⟨%s,\n     %s,\n     %s,\n     [%s]⟩,\n     %s)' % (
               ca.state(c.a), cb.state(c.b), facts(F), ', '.join(map(access, Q)), script(c.script, P.cuts, {}))
               for c, (F, Q) in zip(cuts, split)),
           'theorem ok : cert.ok = true := krfl%']
    out.append(decoded(A, B, f, g, label))
    own = ' (own : host.indirect = none)' if P.priv else ''
    hp = '(fun _ => own)' if P.priv else '(fun h => absurd h (by decide))'
    ty = '⟨%s, %s⟩' % (types(ps), types(rs))
    left, right = ('invoke host %s %s.module %d args %%s' % x for x in (('l', A, f), ('r', B, g)))
    runs = '(left : %s ≠ .oof) (right : %s ≠ .oof)' % (left, right)
    trap = 'Fails (%s) ∨\n      ' % left if P.dbg else ''
    if any_ and P.K:
        a = ('st',) * 2
        out.append("""theorem agree {σ : Type} (host : Host σ) (l r : Nat) (args : List Value) (st : Store σ)%s
    (typed : args.map tyOf = %s) (globals : st.globals.map tyOf = %s)
    (sp : BitVec 32) (pointer : st.globals[%d]? = some (.i32 sp)) (room : %d ≤ sp.toNat) (inside : sp.toNat ≤ st.mem.size)
    (separate : Apart %s.module host %d args st (sp.toNat - %d) sp.toNat)
    %s :
    %sSameOutside %d (sp.toNat - %d) sp.toNat (%s) (%s) :=
  FCert.%s cert host %s ok %s%s rfl rfl rfl rfl rfl (ft := %s) krfl%% args typed st globals sp pointer room inside separate l r left right""" %
                   (own, types(ps), types(P.A.gts), P.spi, P.K, B, g, P.K, runs % a, trap and trap % 'st', P.spi, P.K, left % 'st', right % 'st',
                    'checked' if P.dbg else 'outside', types(P.A.gts), '' if P.dbg else 'rfl ', hp, ty))
    elif any_:
        out.append("""theorem agree {σ : Type} (host : Host σ) (l r : Nat) (args : List Value) (st : Store σ)%s
    (typed : args.map tyOf = %s) (globals : st.globals.map tyOf = %s)
    %s :
    %s%s = %s :=
  %s (FCert.unless_trap cert host %s ok %s rfl rfl rfl rfl rfl rfl (by decide) (ft := %s) krfl%% args typed st globals l r left right)""" %
                   (own, types(ps), types(P.A.gts), runs % ('st', 'st'), trap and trap % 'st', left % 'st', right % 'st',
                    'FCert.or_fails cert host' if P.dbg else 'FCert.sure cert host rfl', types(P.A.gts), hp, ty))
    else:
        sa, sb = ('⟨mem, [%s], w⟩' % ', '.join(map(value, x)) for x in (ia, ib))
        hi = sp.n
        frame = '\n    (separate : Apart %s.module host %d args %s %d %d)' % (B, g, sb, hi - P.K, hi) if P.K else ''
        rho = {}
        for tmpl, c in ((P.ga, ia), (P.gb, ib)):
            for v, x in zip(tmpl, c):
                if v.h[0] == 'var':
                    rho[v.n] = x
        out.append("""theorem agree {σ : Type} (host : Host σ) (l r : Nat) (args : List Value) (mem : Mem) (w : World σ)%s
    (typed : args.map tyOf = %s) (size : %d ≤ mem.size)%s
    %s :
    %sFRel cert.base (itp cert.base host) %d %d %d (%s) (%s) :=
  %s (FCert.finished cert host %d ok %s (ft := %s) krfl%% args typed %s %s rfl rfl (fun _ => .l []) rfl rfl
    size rfl (by decide) (Nat.le_trans (by decide) size) %s l r left right)""" %
                   (own, types(ps), max(P.min, hi), frame, runs % (sa, sb), trap and trap % sa, P.spi, hi - P.K, hi, left % sa, right % sb,
                    'FCert.or_fails cert host' if P.dbg else 'FCert.sure cert host rfl', hi, hp, ty, sa, sb,
                    'separate' if P.K else '(Apart.empty _ _ _ _ _ (Nat.le_refl _))'))
        if P.min < hi:
            return None
    out.append('#print axioms agree\n#print axioms decoded\nend ' + name)
    return '\n'.join(out)


def places(l):
    return '[%s]' % ', '.join('(%d, %d)' % x for x in sorted(l))


def stack_theorem(P, order, cuts, A, B, name, label):
    """Lean text for a pair of class S3 or S4 with a certificate of `Sim/Stack.lean`"""
    f, g = P.root
    ca, cb = Code(P.A, A + '.module'), Code(P.B, B + '.module')
    ps, rs = P.A.ftype(f)
    any_, pairs = P.mode == 'any', order[1:]
    out = ['namespace ' + name, 'def cert : TCert where',
           '  base := { A := %s.module, B := %s.module, priv := %s, ga := %s, gb := %s, min := %d, pairs := [], cuts := [] }' %
           (A, B, str(P.priv).lower(), tms(P.ga), tms(P.gb), P.min),
           '  ea := ' + tms(P.ea), '  eb := ' + tms(P.eb), '  sa := ' + tm(P.sa), '  i := 0', "  i' := %d" % P.spj, '  K := %d' % P.K]
    for key, lay in zip(('lay', "lay'"), P.lay):
        out.append('  %s := [%s]' % (key, ', '.join('(.%s, %d)' % (o, P.K - d) for o, d in lay)))
    out += ['  own := ' + places(P.own[0]), "  own' := " + places(P.own[1]), '  rb := %s' % str(P.rb).lower(), '  dbg := %s' % str(P.dbg).lower(),
            '  nr := [%s]' % ', '.join(map(str, support(P.A, P.gone))),
            '  pairs := [%s]' % ',\n    '.join('(%d, %d, %s)' % (*p, script(P.pairs[p], P.cuts, P.pair_index)) for p in pairs),
            '  f := %d' % f, '  g := %d' % g, '  script := ' + script(P.pairs['R'], P.cuts, P.pair_index),
            '  cuts := [%s]' % ',\n    '.join('(⟨%s,\n     %s,\n     %s, []⟩,\n     %s)' % (
                ca.state(c.a), cb.state(c.b), facts(c.facts), script(c.script, P.cuts, P.pair_index)) for c in cuts),
            'theorem ok : cert.ok = true := krfl%', decoded(A, B, f, g, label)]
    own = ' (own : host.indirect = none)' if P.priv else ''
    hp = '(fun _ => own)' if P.priv else '(fun h => absurd h (by decide))'
    ty = '⟨%s, %s⟩' % (types(ps), types(rs))
    left, right = ('invoke host %s %s.module %d args %%s' % x for x in (('l', A, f), ('r', B, g)))
    if any_:
        sa = sb = 'st'
        what = 'SameButStack 0 %s sp.toNat'
        hi = 'sp.toNat'
    else:
        sa, sb = ('⟨mem, [%s], w⟩' % ', '.join(map(value, x)) for x in (P.ia, P.ib))
        hi = str(P.sa.n)
        what = 'TRel cert (itpT cert host %%s %s) %s %s mem mem' % (hi, hi, hi)
    lo = 'lo' if pairs else '(%s - %d)' % (hi, P.K)
    room = ' (lo : Nat) (room : lo + %d ≤ %s)' % (P.K, hi) if pairs else ' (room : %d ≤ %s)' % (P.K, hi) if any_ else ''
    prem = '    (separate : Separate %s.module host %d args %s %s %s %s)\n    (separate\' : Separate %s.module host %d args %s %s %s %s)\n' % (
        A, f, sa, places(P.own[0]), lo, hi, B, g, sb, places(P.own[1]), lo, hi)
    r1 = r2 = '(fun h => absurd rfl h)'
    if pairs:
        prem += '    (stack : StackRoom %s.module host %d args %s 0 (lo + %d))\n' % (A, f, sa, P.K)
        r1, r2 = '(fun _ => stack)', '(fun _ h => absurd h (by decide))'
        if P.rb:
            prem += "    (stack' : StackRoom %s.module host %d args %s 0 (lo + %d))\n" % (B, g, sb, P.K)
            r2 = "(fun _ _ => stack')"
    runs = '(left : %s ≠ .oof) (right : %s ≠ .oof)' % (left % sa, right % sb)
    claim = '%s%s (%s) (%s)' % ('Fails (%s) ∨\n      ' % (left % sa) if P.dbg else '', what % lo, left % sa, right % sb)
    end = 'TCert.or_fails cert host' if P.dbg else 'TCert.sure cert host rfl'
    k = lo if pairs else '_'
    if any_:
        le = 'room' if pairs else '(by show _ - %d + %d ≤ _; omega)' % (P.K, P.K)
        out.append("""theorem agree {σ : Type} (host : Host σ) (l r : Nat) (args : List Value) (st : Store σ)%s
    (typed : args.map tyOf = %s) (globals : st.globals.map tyOf = %s)
    (sp : BitVec 32) (pointer : st.globals[0]? = some (.i32 sp))%s (inside : sp.toNat ≤ st.mem.size)
    (small : st.mem.size ≤ 4294967296)
%s    %s :
    %s :=
  %s (TCert.outside cert host %s ok %s rfl rfl rfl rfl rfl rfl rfl (ft := %s) krfl%% args typed (by decide) st globals sp pointer
    %s %s inside small separate separate' %s %s l r left right)""" % (
            own, types(ps), types(P.A.gts), room, prem, runs, claim, end, types(P.A.gts), hp, ty, lo, le, r1, r2))
    else:
        if P.min < P.sa.n:
            return None
        le = 'room' if pairs else '(by decide)'
        g4 = '(fun v h => by cases h; rfl)' if P.spj == 0 else '(fun v h => by cases h)'
        out.append("""theorem agree {σ : Type} (host : Host σ) (l r : Nat) (args : List Value) (mem : Mem) (w : World σ)%s
    (typed : args.map tyOf = %s) (size : %d ≤ mem.size) (small : mem.size ≤ 4294967296)%s
%s    %s :
    %s :=
  %s (TCert.finished cert host %s %s ok %s (ft := %s) krfl%% args typed %s %s rfl rfl (fun _ => .l []) rfl rfl
    rfl rfl %s size %s (Nat.le_trans (by decide) size) small
    (fun fn h => separate fn %s h krfl%%) (fun fn h => separate' fn %s h krfl%%) (fun e fn h => %s fn %s h krfl%%)
    (fun e e' fn h => %s fn %s h krfl%%) l r left right)""" % (
            own, types(ps), P.min, room, prem, runs, claim, end, lo, hi, hp, ty, sa, sb, g4, le, ty, ty,
            '(stack)' if pairs else '(absurd rfl e)', ty, "(stack')" if pairs and P.rb else "(absurd e' (by decide))" if pairs else '(absurd rfl e)', ty))
    out.append('#print axioms agree\n#print axioms decoded\nend ' + name)
    return '\n'.join(out)


def decoded(A, B, f, g, label):
    e = symbol(label)
    dec = ('decode {a}.bytes = some {a}.module ∧ decode {b}.bytes = some {b}.module ∧\n'
           '    {a}.module.exports.filter (fun e => e.name == {e}) = [⟨{e}, 0, {f}⟩] ∧\n'
           '    {b}.module.exports.filter (fun e => e.name == {e}) = [⟨{e}, 0, {g}⟩]').format(a=A, b=B, e=e, f=f, g=g)
    return 'theorem decoded : %s :=\n  ⟨%s⟩' % (dec, '%s.decode_eq, %s.decode_eq, krfl%%, krfl%%' % (A, B))


def theorem(P, order, cuts, A, B, name, label):
    """Lean text for one pair; `A` and `B` are the namespaces of the two decoded modules"""
    f, g = P.root
    init = P.mode == 'init'
    pairs = [p for p in order if not (init and p == P.root)]
    ix = {p: i for i, p in enumerate(pairs)}
    cutd = P.cuts
    ca, cb = Code(P.A, A + '.module'), Code(P.B, B + '.module')

    def pair(p):
        return '(%d, %d, %s)' % (p[0], p[1], script(P.pairs[p], cutd, ix))
    ps, rs = P.A.ftype(f)
    out = ['namespace ' + name, 'def cert : Cert where', '  A := %s.module' % A, '  B := %s.module' % B,
           '  priv := %s' % str(P.priv).lower(), '  ga := ' + tms(P.ga), '  gb := ' + tms(P.gb), '  min := %d' % P.min,
           '  pairs := [%s]' % ',\n    '.join(map(pair, pairs)),
           '  cuts := [%s]' % ',\n    '.join('(⟨%s,\n     %s,\n     %s⟩,\n     %s)' % (ca.state(c.a), cb.state(c.b), facts(c.facts),
                                                                               script(c.script, cutd, ix)) for c in cuts),
           'theorem ok : cert.ok = true := krfl%']
    out.append(decoded(A, B, f, g, label))
    priv = ' (own : host.indirect = none)' if P.priv else ''
    hp = '(fun _ => own)' if P.priv else '(fun h => absurd h (by decide))'
    ty = '⟨%s, %s⟩' % (types(ps), types(rs))

    def runs(a, b):
        return ('(left : invoke host lo %s.module %d args %s ≠ .oof) (right : invoke host hi %s.module %d args %s ≠ .oof)'
                % (A, f, a, B, g, b), 'invoke host lo %s.module %d args %s' % (A, f, a), 'invoke host hi %s.module %d args %s' % (B, g, b))
    if P.mode == 'any':
        h, l, r = runs('st', 'st')
        out.append('''theorem agree {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (st : Store σ)%s
    (typed : args.map tyOf = %s) (globals : st.globals.map tyOf = %s)
    %s :
    %s =
      %s :=
  RRel.eq (C := cert) rfl (Cert.finished cert host ok %s (k := 0) rfl (ft := %s) krfl%% args typed st st
    (SRel.same (gts := %s) rfl rfl st globals) (Nat.zero_le _) lo hi left right)''' %
                   (priv, types(ps), types(P.A.gts), h, l, r, hp, ty, types(P.A.gts)))
    else:
        ia, ib = (tuple(S.constant(T, i) for T, _, i in M.m.globals) for M in (P.A, P.B))
        if None not in ia + ib:
            sa, sb = ('⟨mem, [%s], w⟩' % ', '.join(map(value, x)) for x in (ia, ib))
            h, l, r = runs(sa, sb)
            stm = '''theorem agree {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (mem : Mem) (w : World σ)%s
    (typed : args.map tyOf = %s) (size : %d ≤ mem.size)
    %s :
    RRel cert (itp cert host) (%s)
      (%s) :=
''' % (priv, types(ps), P.min, h, l, r)
            rho = {}
            for tmpl, c in ((P.ga, ia), (P.gb, ib)):
                for v, x in zip(tmpl, c):
                    if v.h[0] == 'var':
                        rho[v.n] = x
            if any(rho[v.n] is not x for v, x in zip(P.gb, ib) if v.h[0] == 'var') or \
                    any(rho[v.n] is not x for v, x in zip(P.ga, ia) if v.h[0] == 'var'):
                stm = None
        else:
            stm = None
        if init:
            out.append('def root : Nat × Nat × Prf := %s' % pair(P.root))
            out.append('theorem root_ok : cert.okRoot %s %s root = true := krfl%%' % (tms(P.ea), tms(P.eb)))
            out.append(stm + '  Cert.finished_at cert host ok %s root_ok (ft := %s) krfl%% args typed '
                       '%s %s rfl rfl (fun _ => .l []) rfl rfl size lo hi left right' % (hp, ty, sa, sb))
        else:
            h, l, r = runs('st', "st'")
            out.append('''theorem related {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (st st' : Store σ)%s
    (typed : args.map tyOf = %s) (same : SRel cert (itp cert host) st st') (size : %d ≤ st.mem.size)
    %s :
    RRel cert (itp cert host) (%s)
      (%s) :=
  Cert.finished cert host ok %s (k := 0) rfl (ft := %s) krfl%% args typed st st' same size lo hi left right''' %
                       (priv, types(ps), P.min, h, l, r, hp, ty))
            if stm:
                f_ = 'fun i => match i with %s | _ => .l []' % ' '.join('| %d => .v (%s)' % (v, value(x)) for v, x in sorted(rho.items()))
                out.append(stm + "  related host lo hi args _ _%s typed ⟨rfl, rfl, %s, rfl, rfl⟩ size left right" % (' own' if P.priv else '', f_))
            else:
                return None
    out.append('#print axioms agree\n#print axioms decoded\nend ' + name)
    return '\n'.join(out)
