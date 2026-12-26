#!/usr/bin/env python3
"""Does the trap regression see a store that is rolled back or restored from an old copy?

  python3 bench/trap_mutants.py [--name RUN] [--only RE] [--keep]

bench/trap_store.py passes on the semantics as it is.  That says little unless the same
cases *fail* when the semantics is wrong in the way issue #6 describes.  This script
makes it wrong on purpose, one way at a time: it copies lean/ to a temporary directory,
replaces one piece of the linking semantics or of a runner by a version that loses,
rolls back or fails to write back state at a trap or an exit, builds the runners there,
and runs bench/trap_store.py against those binaries (`W2L_BIN`; the stated expectations
decide, the reference runtimes are not needed).

A mutant is *killed* when at least one case fails.  Every mutant must be killed; the
table says by which cases.  The first row is the unmodified copy and must pass.

Nothing of the repository is modified.
"""
import argparse, json, os, re, shutil, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)

# In lean/Wasm2Lean/Link.lean two theorems restate definitions that some mutants change
# (`call_inst`, `host_call_inst`); a mutant of such a definition also gives up the proof,
# or the copy would not build.  (That the proof breaks is itself a check, but not the
# one measured here.)
GIVE_UP_CALL_INST = ('Wasm2Lean/Link.lean', '''      | .unsupported => .unsupported := by
  simp only [call, callWith, hi, host]''', '''      | .unsupported => .unsupported := by
  sorry''')
GIVE_UP_HOST_CALL_INST = ('Wasm2Lean/Link.lean', '''      back jt it (invoke (host insts ext n j) n jt.mod g args (enter it jt mem globals ps)) := by
  simp only [host, hostWith, hi, hf, hj]''', '''      back jt it (invoke (host insts ext n j) n jt.mod g args (enter it jt mem globals ps)) := by
  sorry''')

# The runner needs from SoundnessLink only the check of the layout (`Link.typed`).  The theorems
# after it are about the unmodified semantics, and the proofs break on five of the mutants
# below; the copy leaves them out, or those mutants would not be run at all.
PROOFS_FROM = 'Wasm2Lean/SoundnessLink.lean', '/-- globals of the program have their types, and the state of the outside'


def without_proofs(lean):
    rel, marker = PROOFS_FROM
    path = os.path.join(lean, rel)
    text = open(path).read()
    if text.count(marker) != 1:
        sys.exit('trap_mutants: %s no longer has the place where its proofs begin' % rel)
    open(path, 'w').write(text[:text.index(marker)] + 'end Link\nend Wasm2Lean\n')


# (id, what is wrong, file, exact text, replacement[, more edits (file, text, replacement)])
MUTANTS = [
    ('none', 'the semantics as it is', None, None, None),
    ('link-callee-not-written-back',
     'a callee that trapped is not written back before the caller resumes (the state lost in issue #6)',
     'Wasm2Lean/Link.lean',
     '''  | .trap st =>
    match resume it caller st with
    | (mem, gs, ps) => .trap mem gs ps''',
     '''  | .trap st =>
    match checkout caller st.world.hs with
    | (mem, gs, ps) => .trap mem gs ps'''),
    ('link-exit-callee-not-written-back',
     'a callee that exited is not written back',
     'Wasm2Lean/Link.lean',
     '''  | .exit c st =>
    match resume it caller st with
    | (mem, gs, ps) => .exit c mem gs ps''',
     '''  | .exit c st =>
    match checkout caller st.world.hs with
    | (mem, gs, ps) => .exit c mem gs ps'''),
    ('link-toplevel-rollback',
     'a call from outside that traps leaves the program state it started from',
     'Wasm2Lean/Link.lean',
     '''      | .trap st => .trap (leave it st)
      | .exit c st => .exit c (leave it st)
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- **Call function''',
     '''      | .trap st => .trap ps
      | .exit c st => .exit c (leave it st)
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- **Call function''', GIVE_UP_CALL_INST),
    ('link-toplevel-exit-rollback',
     'a call from outside that exits leaves the memories and globals it started from (the outside state is kept)',
     'Wasm2Lean/Link.lean',
     '''      | .trap st => .trap (leave it st)
      | .exit c st => .exit c (leave it st)
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- **Call function''',
     '''      | .trap st => .trap (leave it st)
      | .exit c st => .exit c { ps with hs := st.world.hs.hs, trace := st.world.hs.trace }
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- **Call function''', GIVE_UP_CALL_INST),
    ('link-stale-caller-snapshot',
     'after a callee trapped, the caller stops with the memory and globals it had before the call '
     '(an old copy over newer shared state)',
     'Wasm2Lean/Link.lean',
     '''            | some jt => back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps))
            | none => .invalid
          | some .ext =>''',
     '''            | some jt =>
              match back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps)) with
              | .trap _ gs' ps' => .trap mem globals (commit it mem globals ps')
              | r => r
            | none => .invalid
          | some .ext =>''', GIVE_UP_HOST_CALL_INST),
    ('link-indirect-stale-caller-snapshot',
     'the same through a shared table: the caller of an indirect call that trapped keeps its old memory',
     'Wasm2Lean/Link.lean',
     '''                if jt.mod.funcType g = some ft then
                  back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps))''',
     '''                if jt.mod.funcType g = some ft then
                  match back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps)) with
                  | .trap _ gs' ps' => .trap mem gs' ps'
                  | r => r'''),
    ('link-outside-trap-drops-globals',
     'when the outside traps, the globals of the caller are replaced by their values of the program state '
     '(those of the last commit, older than the caller\'s)',
     'Wasm2Lean/Link.lean',
     '''  | .trap mem globals hs => .trap mem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }''',
     '''  | .trap mem globals hs => .trap mem (globals.map fun _ => Value.i32 0#32) { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }'''),
    ('link-outside-exit-drops-globals',
     'the same when the outside exits (`proc_exit`): the globals the caller had set are not in the state of the exit',
     'Wasm2Lean/Link.lean',
     '''  | .exit c mem globals hs => .exit c mem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }''',
     '''  | .exit c mem globals hs => .exit c mem (globals.map fun _ => Value.i32 0#32) { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }'''),
    ('link-outside-trap-drops-memory',
     'when the outside traps, the memory of the caller is lost',
     'Wasm2Lean/Link.lean',
     '''  | .trap mem globals hs => .trap mem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }''',
     '''  | .trap mem globals hs => .trap emptyMem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }'''),
    ('runner-link-invoke-rollback',
     'the script runner of the linking semantics keeps the state from before an invocation that trapped '
     '(what it did before issue #6)',
     'Spec.lean',
     '''          | .trap ps' => return ({ s with ps := ps' }, "trap")''',
     '''          | .trap ps' => return (s, "trap")'''),
    ('runner-link-instantiation-rollback',
     'an instantiation that trapped leaves the program state from before it',
     'Spec.lean',
     '''        ({ s with mods := mods', layout := layout, ps := ps' }, none, "insttrap")''',
     '''        ({ s with mods := mods', layout := layout, ps := ps0 }, none, "insttrap")'''),
    ('runner-instance-rollback',
     'the script runner of one module keeps the store from before an invocation that trapped',
     'Spec.lean',
     '''        | .trap st' => return ({ s with insts := s.insts.set! i (some ⟨inst.m, st'⟩) }, "trap")''',
     '''        | .trap st' => return (s, "trap")'''),
    ('wasi-reader-after-trap-on-initial-store',
     'the WASI runner calls the readers on the store of the program start instead of the one the trap left',
     'WasiMain.lean',
     '''    | .trap st => ("trap", 134, some st)''',
     '''    | .trap st => ("trap", 134, some { st0 with world := st.world })'''),
    ('wasi-reader-after-exit-on-initial-store',
     'the same after `proc_exit`',
     'WasiMain.lean',
     '''    | .exit c st => ("exit", c.toNat.toUInt32, some st)''',
     '''    | .exit c st => ("exit", c.toNat.toUInt32, some { st0 with world := st.world })'''),
    ('wasi-trap-drops-output',
     'what the program wrote to its standard output before it trapped is lost',
     'WasiMain.lean',
     '''    | .trap st => ("trap", 134, some st)''',
     '''    | .trap st => ("trap", 134, some { st with world := st0.world })'''),
    ('wasi-exit-drops-output',
     'what the program wrote to its standard output before it exited is lost',
     'WasiMain.lean',
     '''    | .exit c st => ("exit", c.toNat.toUInt32, some st)''',
     '''    | .exit c st => ("exit", c.toNat.toUInt32, some { st with world := st0.world })'''),
]


def sh(cmd, cwd, env=None, timeout=1800):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env, timeout=timeout)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None)
    ap.add_argument('--only', default=None)
    ap.add_argument('--keep', action='store_true', help='keep the temporary copy')
    a = ap.parse_args()
    tmp = tempfile.mkdtemp(prefix='w2l-mut-')
    lean = os.path.join(tmp, 'lean')
    shutil.copytree(os.path.join(TOP, 'lean'), lean, symlinks=True,
                    ignore=shutil.ignore_patterns('Generated', 'scratch'))
    os.makedirs(os.path.join(lean, 'Generated'), exist_ok=True)
    without_proofs(lean)
    rows, wrong = [], 0
    t00 = time.time()
    for mid, what, rel, old, new, *more in MUTANTS:
        if a.only and mid != 'none' and not re.search(a.only, mid):
            continue
        t0 = time.time()
        saved, missing = {}, None
        for erel, eold, enew in ([(rel, old, new)] + list(more) if rel else []):
            path = os.path.join(lean, erel)
            text = open(path).read()
            saved.setdefault(erel, text)
            if text.count(eold) != 1:
                missing = 'the text to replace occurs %d times in %s' % (text.count(eold), erel)
                break
            open(path, 'w').write(text.replace(eold, enew))
        if missing:
            for erel, text in saved.items():
                open(os.path.join(lean, erel), 'w').write(text)
            rows.append({'mutant': mid, 'what': what, 'status': 'not applicable: ' + missing})
            wrong += 1
            print('??   %-40s %s' % (mid, missing))
            continue
        b = sh(['lake', 'build', 'w2lspec', 'w2lwasi', 'w2llink'], lean)
        if b.returncode != 0:
            err = [l for l in (b.stdout + b.stderr).split('\n') if 'error' in l][:2]
            status, failed = 'does not build', []
            killed = False                 # a mutant that does not build tests nothing
            detail = ' | '.join(err)[:300]
        else:
            env = dict(os.environ, W2L_BIN=os.path.join(lean, '.lake', 'build', 'bin'))
            r = sh([sys.executable, os.path.join(ROOT, 'trap_store.py'), '--no-refs'], TOP, env=env)
            failed = re.findall(r'^FAIL (\S+)', r.stdout, re.M)
            last = [l for l in r.stdout.split('\n') if l.strip()][-1:] or ['']
            killed = bool(failed)
            status = 'killed' if killed else 'passes'
            detail = last[0][:200]
        for erel, text in saved.items():
            open(os.path.join(lean, erel), 'w').write(text)
        good = (status == 'passes') if mid == 'none' else killed
        wrong += not good
        rows.append({'mutant': mid, 'what': what, 'file': rel, 'status': status, 'failed_cases': failed, 'as_expected': good,
                     'seconds': round(time.time() - t0, 1), 'detail': detail})
        print('%-4s %-40s %-14s %s' % ('ok' if good else 'BAD', mid, status,
                                       ', '.join(failed) if failed else detail), flush=True)
    n = len([r for r in rows if r['mutant'] != 'none'])
    k = len([r for r in rows if r['mutant'] != 'none' and r.get('status') == 'killed'])
    print('%d mutants, %d killed by bench/trap_store.py; the unmodified copy %s  (%.0f s)' % (
        n, k, 'passes' if rows and rows[0].get('status') == 'passes' else 'DOES NOT PASS', time.time() - t00))
    if a.name:
        out = os.path.join(ROOT, 'results', a.name)
        os.makedirs(out, exist_ok=True)
        rev = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=TOP, capture_output=True, text=True).stdout.strip()
        json.dump({'run': a.name, 'commit': rev, 'mutants': n, 'killed': k, 'rows': rows}, open(os.path.join(out, 'trap_mutants.json'), 'w'), indent=1)
    if a.keep:
        print('copy kept in ' + tmp)
    else:
        shutil.rmtree(tmp, ignore_errors=True)
    sys.exit(1 if wrong else 0)


if __name__ == '__main__':
    main()
