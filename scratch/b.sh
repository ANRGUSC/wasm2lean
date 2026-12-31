# b.sh MODULES...: build and return the errors
cd lean; ( time lake build "$@" ) > "$ADHOC_OUT/build.txt" 2>&1; r=$?
python3 - "$ADHOC_OUT/build.txt" <<'P'
import sys,re
t=open(sys.argv[1]).read()
open(sys.argv[1],'w').write('\n'.join(l for l in t.split('\n') if not re.match(r'^(✔|ℹ|⚠)',l))[:60000])
P
grep -c "error" "$ADHOC_OUT/build.txt"; exit $r
