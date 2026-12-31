# where a proof run spends its time: general notes only, no goals and no values
set -u
id=$1; out=/tmp/w; mkdir -p $out
export W2L_LOG=/tmp/log.txt
python3 - "$id" "$out" > /tmp/res.txt 2>&1 <<'P' &
import sys, os, json, glob
sys.path.insert(0, '.')
from wasm2lean import contract
i, out = sys.argv[1:]
img = glob.glob(os.environ['ADHOC_IMAGES'] + '/**/' + i + '*.wasm', recursive=True)
c = os.environ['CC2LEAN_COHORT']
r = contract.prove(img[0], c + '/contracts/dev/' + i, c + '/kit/lean/CC2Lean.lean', out, 290, True)
print(json.dumps({k: r.get(k) for k in ('id', 'label', 'seconds', 'cpu', 'rss_mb')}))
P
wait
tail -1 /tmp/res.txt | cut -c1-300
grep -a -E "^[0-9]+ (note (time|tree|table index|no bound|constant tables|tables: the|tables: no|the case|finish|block rule|split|any contents)|tt:)|^cut:|^tt:|^bounds|^omega|^upper|^kernel" /tmp/log.txt | sed -E 's/(of values|bounds: numbers).*//; s/, of .*//; s/(exposed for a read).*:/\1:/; s/(no proof by cases).*/\1/' | cut -c1-160 | head -300
