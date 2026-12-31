#!/bin/bash
# scratch/rv44/run.sh cases|faults : reviewer's own cases, not for merging
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
export PYTHONPATH=bench:.
python3 scratch/rv44/cases.py "$1" 2>&1
