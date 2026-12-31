# own examples: result rows and notes; the notes hold no expressions
set -u
d=$1; w=$2; shift 2; mkdir -p "$ADHOC_OUT"
for i in "$@"; do rm -rf /tmp/w; mkdir -p /tmp/w; export W2L_LOG=/tmp/$i.log
python3 - "$d" "$w" "$i" >> "$ADHOC_OUT/rows.txt" 2>&1 <<'P'
import sys, os, json
sys.path.insert(0, '.')
from wasm2lean import contract
d, w, i = sys.argv[1:]
d = os.path.abspath(d)
r = contract.prove("%s/%s.wasm" % (d, w), d + "/" + i, os.getcwd() + "/bench/contracts/example/CC2Lean.lean", "/tmp/w", 290, True)
print(json.dumps({k: str(v)[:300] for k, v in r.items()}))
P
cut -c1-300 /tmp/$i.log | grep -a "note\|^cut\|tt:\|^bounds\|^upper" | head -120 > "$ADHOC_OUT/$i.txt"; done
cut -c1-250 "$ADHOC_OUT/rows.txt"
