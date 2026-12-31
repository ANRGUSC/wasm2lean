"""trace.py MODE ID...: prove own examples (names of bench/test_loops.py) or cohort ids and write what the prover noted, with times.
For a cohort id only labels, numbers and the fixed words of the notes are written, no terms."""
import glob, json, os, re, sys
sys.path[:0] = ['bench', '.']
from wasm2lean import contract
import test_loops as t
mode, ids = sys.argv[1], sys.argv[2:]
out = os.environ.get('ADHOC_OUT', '/tmp/adhoc'); os.makedirs(out, exist_ok=True)
if mode != 'default': os.environ['W2L_LOOPS'] = mode
contract.build_prover()
for i in ids:
    coh = re.fullmatch(r'D\d\d', i)
    d = '/tmp/w/' + i
    if coh:
        w = next(p for p in glob.glob(os.environ['ADHOC_IMAGES'] + '/**/*', recursive=True) if re.search(i + r'(\.wasm|/image\.wasm)$', p))
        c = os.environ['CC2LEAN_COHORT'] + '/contracts/dev/' + i
        kit = contract.find_kit(c)
    else:
        w, c, kit = (t.SCANS if i in t.IN_SCANS else t.WASM), t.write(d + '/c', i), t.KIT
    log = '/tmp/w/' + i + '.log'
    os.environ['W2L_LOG'] = log
    r = contract.prove(w, c, kit, d + '/out', timeout=300, verbose=True)
    print(i, r['label'], r.get('seconds'), 'seconds', r.get('rss_mb'), 'MB', r.get('stages'), flush=True)
    lines, t0 = [] if coh else ['cause ' + r['cause'][:1500]], None
    for l in open(log) if os.path.exists(log) else []:
        m = re.match(r'(\d{3,}) (note .*)', l)
        if not m:
            if not coh: lines.append(l.rstrip())
            elif re.match(r' ?\(?[a-z ]+, \(\d+, \d+\)\)', l.strip()): lines.append('  ' + l.strip())
            continue
        t0 = t0 or int(m[1])
        s = m[2]
        if coh:
            s = re.sub(r'(plan: steps|loop: steps|split) .*', r'\1', s) if 'clock' not in s else s
            s = re.split(r'(?<=no proof with loops): ', s)[0] + (': ' + re.split(r'[:?`(]', s.split('no proof with loops: ')[1])[0][:60] if 'no proof with loops: ' in s else '') if 'clock' not in s else s
            if re.search('open|lists differ|not excluded|leaf open|fast:', s): continue
        lines.append('%.1f %s' % ((int(m[1]) - t0) / 1000, s[:400]))
    open(os.path.join(out, i + '.txt'), 'w').write('\n'.join(lines) + '\n')
