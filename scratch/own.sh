# an own example: result and notes
set -u
d=$1; export W2L_LOG=/tmp/log.txt; mkdir -p /tmp/w
python3 - "$d" "$2" <<'P'
import sys, json
sys.path.insert(0, '.')
from wasm2lean import contract
r = contract.prove('bench/contracts/%s.wasm' % sys.argv[1], 'bench/contracts/' + sys.argv[2], 'bench/contracts/example/CC2Lean.lean', '/tmp/w', 290, True)
print(json.dumps({k: str(v)[:400] for k, v in r.items()}))
P
cut -c1-300 /tmp/log.txt | grep -a "note\|cut\|tt:\|bounds\|upper" | head -150 > "$ADHOC_OUT/log.txt"
