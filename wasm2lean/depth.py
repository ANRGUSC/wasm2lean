"""Kernel certificates for sufficient fuel, independent of symbolic execution.

Python proposes a call graph and depths. Lean checks the entire decoded body of
every included function, including both branches, and that the depths decrease.
No assumptions on host, stack, argument values, globals, or memory are needed.
An invocation can still trap or return invalid or unsupported.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from hashlib import sha256
import re

from . import check as C
from .lift import ModuleLifter
from .props import walk


@dataclass(frozen=True)
class Candidate:
    depth: int
    calls: tuple


def plan(m):
    """Topological order without a recursion limit. Omitted callees block callers."""
    first = m.n_imported_funcs
    pending, callers, ready = {}, defaultdict(list), deque()
    edges = {}
    for f, (_, _, body) in enumerate(m.funcs, first):
        calls = set()
        for ins in walk(body):
            if ins[0] in ('loop', 'call_indirect'):
                break
            if ins[0] == 'call':
                calls.add(ins[1])
        else:
            edges[f] = tuple(sorted(calls))
            pending[f] = len(calls)
            if not calls:
                ready.append(f)
            for g in calls:
                callers[g].append(f)
    result = {}
    while ready:
        f = ready.popleft()
        calls = edges[f]
        result[f] = Candidate(1 + max((result[g].depth for g in calls), default=0), calls)
        for h in callers[f]:
            pending[h] -= 1
            if pending[h] == 0:
                ready.append(h)
    return result


def select(candidates, roots):
    """Keep the transitive dependencies of just the eligible requested roots."""
    needed = set()
    todo = [f for f in roots if f in candidates]
    while todo:
        f = todo.pop()
        if f not in needed:
            needed.add(f)
            todo.extend(candidates[f].calls)
    return {f: v for f, v in candidates.items() if f in needed}


def declarations(candidates):
    out = []
    for f, candidate in candidates.items():
        budget = candidate.depth - 1
        proof = f'(CallDepth.empty module {budget})'
        for g in reversed(candidate.calls):
            proof = f'(CallDepth.more f{g}.depth (by decide) {proof})'
        out.append(f'theorem f{f}.depth : CallDepth.Bound module {f} {candidate.depth} :=\n'
                   f'  CallDepth.certify module {f} {budget} {list(candidate.calls)} krfl% {proof}')
        out.append(f'#print axioms f{f}.depth')
    return out


class DepthLifter(ModuleLifter):
    """Add declarations inside the existing module and decode axiom audit."""

    def __init__(self, data, name):
        super().__init__(data, name)
        self.candidates = plan(self.m)

    def entries(self):
        return super().entries() + declarations(self.candidates)


_DEPTH_AXIOMS = re.compile(r"'([\w.]+\.depth)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)


def verdicts(ml, checked):
    """Require success for the entire file set and a kernel audit for each bound."""
    if (not checked['ok'] or checked['bad'] or checked['unstarted'] or checked['timed_out']
            or not C.audit_clean(checked['audit'])):
        return {}
    audited = {}
    for name, values in _DEPTH_AXIOMS.findall(checked['out']):
        if name in audited:
            return {}
        audited[name] = sorted(a.strip() for a in values.split(',') if a.strip())
    result = {}
    for f, candidate in ml.candidates.items():
        name = f'{ml.name}.f{f}.depth'
        if name not in audited or not set(audited[name]) <= C.STD_AXIOMS:
            return {}
        result[f] = dict(status='proved', derivation='call-depth', theorem=name,
                         fuel=candidate.depth, axioms=audited[name], kernel_only=True, hyps=[], named=[])
    return result


def check(ml, roots, outdir, jobs=1, timeout=1800):
    """Check exact bytes and the reference interpreter theorem directly.

    No lifted node equations are needed here. This is a separate certificate
    and should never be counted as a successful lift of the requested roots.
    """
    ml.candidates = select(ml.candidates, roots)
    checked = C.check(ml, outdir, jobs=jobs, timeout=timeout, only=set(), olean=True)
    return checked, verdicts(ml, checked)


def describe(name, v):
    print(f"PROVED  `{name}` cannot exhaust fuel at budgets ≥ {v['fuel']} "
          f"(theorem {v['theorem']}, kernel only).")
    print('  For all hosts, arguments and stores. Traps, invalid and unsupported results are still possible.')


def cli(ml, roots, outdir, jobs, timeout):
    checked, verified = check(ml, roots, outdir, jobs, timeout)
    names = {i: n.decode('utf8', 'replace') for n, k, i in ml.m.exports if k == 0}
    report = dict(input_sha256=sha256(ml.data).hexdigest(), functions=[], audit=checked['audit'])
    for f in roots:
        name = names.get(f) or ml.m.func_names.get(f, '')
        v = verified.get(f, dict(status='failed'))
        report['functions'].append(dict(name=name, function=f, kind='loop-free',
                                        attempted=True, fuel=ml.candidates[f].depth, terminates=v))
        if f in verified:
            describe(name or f, v)
    if verified:
        print('  Exact decode and call-depth proof only. No lifted node equations were requested.')
    else:
        print('NOT PROVED: call-depth certificate or audit failed')
        print(checked['out'][-1200:])
    print(f'Lean files: {outdir}')
    return report, bool(verified)
