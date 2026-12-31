# run.sh TAGS LIMIT CASES...   TAGS: head,base,old
set -u
mkdir -p "$ADHOC_OUT"; here=$(pwd); tags=$1; limit=$2; shift 2
grep -m1 "model name" /proc/cpuinfo > "$ADHOC_OUT/0rows.txt"
for t in ${tags//,/ }; do
  case $t in head) c=f05ed2da31c52ccc69ae46a85a506fe8ff419557;; base) c=bfb31c203413cc7b5976f1c232dfffad4223a18d;; old) c=638eed5;; esac
  git cat-file -e $c^{commit} 2>/dev/null || git fetch -q --unshallow https://github.com/ANRGUSC/wasm2lean multi-agent agent/surge/wasm-d31 || git fetch -q https://github.com/ANRGUSC/wasm2lean multi-agent agent/surge/wasm-d31
  git worktree add --detach /tmp/v-$t $c && cp -r lean/.lake /tmp/v-$t/lean/ 
  (cd /tmp/v-$t && python3 -c "from wasm2lean import contract; contract.build_prover()") > "$ADHOC_OUT/build-$t.txt" 2>&1
done
if [ "$1" = rows ]; then shift; n=$1; shift
  for k in $(seq $n); do for t in ${tags//,/ }; do
    (cd /tmp/v-$t && python3 bench/contracts/run.py "$CC2LEAN_COHORT" "$ADHOC_IMAGES" /tmp/r-$t-$k "$@" -j 1 -t 300 --json /tmp/r-$t-$k.json > /dev/null 2>&1)
    python3 -I - /tmp/r-$t-$k.json $t $k >> "$ADHOC_OUT/0rows.txt" <<'P'
import json, sys
for r in json.load(open(sys.argv[1])): print(sys.argv[2], sys.argv[3], r['id'], r['label'], r.get('together') or r.get('seconds'), round(r.get('peak_mb') or r.get('rss_mb') or 0))
P
  done; done
else
  [ "$1" = true ] && set -- $(ls -d scratch/cases/c_* | xargs -n1 basename)
  [ "$1" = false ] && set -- $(ls -d scratch/cases/w_* | xargs -n1 basename)
  for i in "$@"; do for t in ${tags//,/ }; do python3 scratch/run.py /tmp/v-$t $here/scratch/cases/$i $limit $t; done; done
fi
echo done
