# the time limit of the trial cases, old and new rule: which answer does the log give?
for n in tr_excluded tr_masked; do for ms in 20 40 60 80 100 130 160 200 300 10000; do for old in no yes; do
  export W2L_TRIAL_MS=$ms; if [ $old = yes ]; then export W2L_OLD_TRIAL=1; else unset W2L_OLD_TRIAL; fi
  python3 - $n $ms $old <<'P'
import os, sys, re
sys.path.insert(0, '.')
from wasm2lean import contract
n, ms, old = sys.argv[1:]
d = os.path.abspath('scratch/cases/' + n); o = '/tmp/o-%s-%s-%s' % (n, ms, old)
r = contract.prove(d + '/x.wasm', d, os.path.abspath('bench/contracts/example/CC2Lean.lean'), o, 40, True)
log = open(o + '/lean.log').read()
print(n, ms, 'old' if old == 'yes' else 'new', r['label'], 'needs:', len(re.findall('needs the data segments', log)), 'out of time:', len(re.findall('trial cases: out of time', log)), 'cases first:', len(re.findall('the cases first', log)), file=open(os.environ['ADHOC_OUT'] + '/trial.txt', 'a'))
P
done; done; done
cat "$ADHOC_OUT/trial.txt"
