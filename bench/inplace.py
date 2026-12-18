#!/usr/bin/env python3
"""Regression: the compiled interpreter writes the memory in place.

  python3 bench/inplace.py [--name RUN] [--limit SECONDS]

Run after `npm ci` in tools and `lake build w2lrun` in lean.

Compiled Lean updates a byte array in place when nothing else refers to it and copies it
otherwise.  A store on a memory of 257 pages (16.8 MB, what `zig cc` gives a C program)
that copies the memory costs 1.4 ms; 200,000 of them cost five minutes instead of a third
of a second.  That is what happened when traps began to carry the store: the trap result
was built, and held the memory, before the write (see `storeD` in
lean/Wasm2Lean/Direct.lean).  The first sign was two WASI programs that ran into the time
limit of the track; nothing computed a wrong value.

This test runs loops of stores on a large memory through `w2lrun`, in the direct-style
interpreter that the runners use, and fails when they are not fast or when the process
grows far beyond the memory of the module:

  fill        200,000 `i32.store8` in a loop
  fill_callee the same loop in a function that the export calls
  call_each   50,000 calls of a function that stores one word
  mfill       20,000 `memory.fill` of 16 bytes
  mcopy       200 `memory.copy` of 64 bytes  (a copy still duplicates the memory: `ByteArray.copySlice`
              with the same array as source and destination; reported, not limited)
  trap_after  1,000 stores, then a store out of bounds: must trap
  grow        `memory.grow` by 4,096 pages (256 MB) on a module of one page.  The reference
              definition appends `ByteArray.mk (Array.replicate n 0)`, which as compiled code
              is an array of boxed bytes, eight times the memory, before it is a byte array;
              a Rust program that reserved 2 GB (the track of workstream H has one) took the
              machine down.  `growD` appends zeros a page at a time.  Limit: four times the
              memory plus 200 MB.  The answer for 16 pages must equal the reference's.

The same module with one page of memory is run in both interpreters (`--cps` is the
reference definition `invoke` as compiled) with 2,000 iterations; their answers, memory
checksums included, must be equal.  The direct-style interpreter on one page and on 257
pages must return the same values for the full count.

The compiled reference definition is not limited here and is not run on the full count:
it still builds the trap result before each write, copies the memory on every store and,
in continuation-passing style, keeps the copies until the call returns (200,000 stores on
one page need 13 GB).  Its resident set for the 2,000 iterations is reported.  It computes
the same values; the runners use it only as a cross-check on short runs (`--cps`).

With `--name`, the measurements are written to bench/results/RUN/inplace.json.
"""
import argparse, json, os, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
RUNNER = os.path.join(TOP, 'lean', '.lake', 'build', 'bin', 'w2lrun')

WAT = '''(module
  (memory (export "memory") %d)
  (func $loop (param $n i32) (local $i i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (i32.store8 (i32.add (i32.const 1024) (i32.and (local.get $i) (i32.const 32767))) (local.get $i))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top))))
  (func $put (param $a i32) (param $v i32) (i32.store (local.get $a) (local.get $v)))
  (func (export "fill") (param $n i32) (result i32) (local $i i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (i32.store8 (i32.add (i32.const 1024) (i32.and (local.get $i) (i32.const 32767))) (local.get $i))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (i32.load (i32.const 1028)))
  (func (export "fill_callee") (param $n i32) (result i32)
    (call $loop (local.get $n))
    (i32.load (i32.const 1028)))
  (func (export "call_each") (param $n i32) (result i32) (local $i i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (call $put (i32.add (i32.const 2048) (i32.shl (i32.and (local.get $i) (i32.const 1023)) (i32.const 2)))
                   (i32.mul (local.get $i) (i32.const 3)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (i32.load (i32.const 2052)))
  (func (export "mfill") (param $n i32) (result i32) (local $i i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (memory.fill (i32.add (i32.const 8192) (i32.and (local.get $i) (i32.const 4095))) (local.get $i) (i32.const 16))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (i32.load (i32.const 8200)))
  (func (export "mcopy") (param $n i32) (result i32) (local $i i32)
    (i32.store (i32.const 16384) (i32.const 0x01020304))
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (memory.copy (i32.add (i32.const 16388) (i32.and (local.get $i) (i32.const 255))) (i32.const 16384) (i32.const 64))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (i32.load (i32.const 16392)))
  (func (export "trap_after") (param $n i32) (result i32)
    (call $loop (local.get $n))
    (i32.store (i32.const -2) (i32.const 1))
    (i32.const 0)))
'''

# memory.grow: one page becomes n + 1, the last byte of the new memory is written and read back
GROW_WAT = '''(module
  (memory (export "memory") 1)
  (func (export "grow") (param $n i32) (result i32) (local $old i32) (local $last i32)
    (local.set $old (memory.grow (local.get $n)))
    (local.set $last (i32.sub (i32.mul (memory.size) (i32.const 65536)) (i32.const 1)))
    (i32.store8 (local.get $last) (i32.const 7))
    (i32.add (i32.mul (memory.size) (i32.const 1000))
             (i32.add (local.get $old) (i32.sub (i32.load8_u (local.get $last)) (i32.const 7))))))
'''
GROW_PAGES = 4096

# (export, argument, time limit applies)
CASES = [('fill', 200000, True), ('fill_callee', 200000, True), ('call_each', 50000, True),
         ('mfill', 20000, True), ('mcopy', 200, False), ('trap_after', 1000, True)]


def build(pages, d):
    wat, wasm = os.path.join(d, 'inplace%d.wat' % pages), os.path.join(d, 'inplace%d.wasm' % pages)
    open(wat, 'w').write(WAT % pages)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    return wasm


def run_measured(wasm, name, arg, cps, limit, d):
    """as `run`, with the peak resident set of the process (a child of a helper, so that
    `getrusage` sees this process alone)"""
    code = ('import resource, subprocess, sys, json, time\n'
            't0 = time.time()\n'
            'try:\n'
            '    p = subprocess.run(sys.argv[2:], capture_output=True, timeout=float(sys.argv[1]))\n'
            '    out = p.stdout.decode("utf8", "replace").strip()\n'
            'except subprocess.TimeoutExpired:\n'
            '    out = "timeout"\n'
            'ru = resource.getrusage(resource.RUSAGE_CHILDREN)\n'
            'print(json.dumps([out, time.time() - t0, ru.ru_maxrss / 1024.0]))\n')
    vec = os.path.join(d, 'v_%s_%d.txt' % (name, arg))
    open(vec, 'w').write('%s|i32:%d|\n' % (name, arg))
    cmd = [sys.executable, '-c', code, str(limit), RUNNER] + (['--cps'] if cps else []) + [wasm, vec]
    r = subprocess.run(cmd, capture_output=True, text=True)
    try:
        out, wall, rss = json.loads(r.stdout.strip().split('\n')[-1])
    except Exception:
        return 'crash: ' + r.stderr[-200:], 0.0, 0.0
    return out, wall, rss


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None)
    ap.add_argument('--limit', type=float, default=30.0, help='seconds allowed per case on 257 pages')
    a = ap.parse_args()
    rows, bad = [], 0
    with tempfile.TemporaryDirectory() as d:
        small, large = build(1, d), build(257, d)
        mem_mb = 257 * 65536 / 1048576.0
        rss_limit = 4 * mem_mb + 200          # the memory, its copy per vector, the decoder; far below a copy per store
        print('direct style on 257 pages: answer, seconds, peak resident MB;  cps*: resident MB of the compiled')
        print('reference definition for %d iterations on one page' % 2000)
        print('%-12s %9s  %-22s %8s %9s %9s   %s' % ('case', 'n', 'answer (257 pages)', 'seconds', 'peak MB', 'cps* MB', 'verdict'))
        for name, n, limited in CASES:
            k = min(n, 2000)
            few_d, _, _ = run_measured(small, name, k, False, 120, d)
            few_c, _, cps_rss = run_measured(small, name, k, True, 120, d)
            small_d, _, _ = run_measured(small, name, n, False, 120, d)
            out, wall, rss = run_measured(large, name, n, False, 600 if not limited else max(a.limit * 4, 120), d)
            why = []
            if few_d != few_c or few_d in ('', 'timeout'):
                why.append('one page, %d iterations: direct `%s`, cps `%s`' % (k, few_d[:60], few_c[:60]))
            val = lambda s: s.split('|')[0]
            if val(out) != val(small_d) or not out:
                why.append('257 pages `%s`, one page `%s`' % (val(out)[:60], val(small_d)[:60]))
            if name == 'trap_after' and out != 'trap':
                why.append('no trap')
            if limited and wall > a.limit:
                why.append('%.1f s, limit %.0f s: the memory is being copied' % (wall, a.limit))
            if limited and rss > rss_limit:
                why.append('%.0f MB resident, limit %.0f MB' % (rss, rss_limit))
            ok = not why
            bad += not ok
            rows.append({'case': name, 'n': n, 'answer': out, 'one_page_direct': small_d,
                         'one_page_few': {'n': k, 'direct': few_d, 'cps': few_c, 'cps_peak_rss_mb': round(cps_rss, 1)},
                         'seconds': round(wall, 2), 'peak_rss_mb': round(rss, 1), 'limited': limited, 'ok': ok, 'why': why})
            print('%-12s %9d  %-22s %8.2f %9.0f %9.0f   %s' % (name, n, val(out)[:22], wall, rss, cps_rss,
                                                             'ok' if ok else 'BAD: ' + '; '.join(why)), flush=True)
        # memory.grow by 4,096 pages
        gw = os.path.join(d, 'grow.wasm')
        open(os.path.join(d, 'grow.wat'), 'w').write(GROW_WAT)
        subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'),
                        os.path.join(d, 'grow.wat'), gw], check=True, capture_output=True)
        few_d, _, _ = run_measured(gw, 'grow', 16, False, 120, d)
        few_c, _, cps_rss = run_measured(gw, 'grow', 16, True, 120, d)
        out, wall, rss = run_measured(gw, 'grow', GROW_PAGES, False, max(a.limit * 4, 120), d)
        grow_mb = (GROW_PAGES + 1) * 65536 / 1048576.0
        grow_limit = 4 * grow_mb + 200        # eight times the memory is what the boxed zeros alone cost
        why = []
        if few_d != few_c or not few_d.startswith('ok '):
            why.append('16 pages: direct `%s`, cps `%s`' % (few_d[:60], few_c[:60]))
        if out.split('|')[0] != 'ok i32:%d' % ((GROW_PAGES + 1) * 1000 + 1):
            why.append('answer `%s`' % out[:60])
        if wall > a.limit:
            why.append('%.1f s, limit %.0f s' % (wall, a.limit))
        if rss > grow_limit:
            why.append('%.0f MB resident, limit %.0f MB: the zeros are built as boxed values' % (rss, grow_limit))
        ok = not why
        bad += not ok
        rows.append({'case': 'grow', 'n': GROW_PAGES, 'answer': out, 'one_page_few': {'n': 16, 'direct': few_d, 'cps': few_c,
                     'cps_peak_rss_mb': round(cps_rss, 1)}, 'seconds': round(wall, 2), 'peak_rss_mb': round(rss, 1),
                     'limited': True, 'ok': ok, 'why': why})
        print('%-12s %9d  %-22s %8.2f %9.0f %9.0f   %s' % ('grow', GROW_PAGES, out.split('|')[0][:22], wall, rss, cps_rss,
                                                         'ok' if ok else 'BAD: ' + '; '.join(why)), flush=True)
    print('in-place writes on a memory of 257 pages, growth by %d pages: %s' % (
        GROW_PAGES, 'all as expected' if not bad else '%d case(s) not as expected' % bad))
    if a.name:
        out = os.path.join(ROOT, 'results', a.name)
        os.makedirs(out, exist_ok=True)
        json.dump({'limit_seconds': a.limit, 'cases': rows}, open(os.path.join(out, 'inplace.json'), 'w'), indent=1)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
