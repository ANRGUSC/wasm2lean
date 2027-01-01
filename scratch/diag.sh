# where a proof run spends its time: general notes only, no goals and no values
set -u
id=$1; out=/tmp/w; mkdir -p $out
export W2L_LOG=/tmp/log.txt
[ -n "${2:-}" ] && export W2L_LOOPS=$2
python3 - "$id" "$out" > /tmp/res.txt 2>&1 <<'P'
import sys, os, json, glob
sys.path.insert(0, '.')
from wasm2lean import contract
i, out = sys.argv[1:]
img = glob.glob(os.environ['ADHOC_IMAGES'] + '/**/' + i + '*.wasm', recursive=True)
c = os.environ['CC2LEAN_COHORT']
r = contract.prove(img[0], c + '/contracts/dev/' + i, c + '/kit/lean/CC2Lean.lean', out, 290, True)
print(json.dumps({k: r.get(k) for k in ('id', 'label', 'seconds', 'cpu', 'rss_mb')}))
P
tail -1 /tmp/res.txt | cut -c1-300
python3 - "$ADHOC_OUT/notes.txt" <<'P'
# time stamp and the first words of each note, without expressions
import re, sys
ok = re.compile(r'^(\d+) note ([a-zA-Z:, -]{3,60})([0-9 ]*)')
t0 = None
with open(sys.argv[1], 'w') as o:
    for l in open('/tmp/log.txt', errors='replace'):
        m = ok.match(l)
        if m:
            t = int(m[1]); t0 = t0 or t
            o.write(f'{(t-t0)/1000:.1f} {m[2]}{m[3][:20]}\n')
P
head -c 6000 "$ADHOC_OUT/notes.txt"
