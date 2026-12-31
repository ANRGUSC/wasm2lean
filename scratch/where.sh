#!/bin/bash
# scratch/where.sh MODE ID...: see where.py
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
python3 scratch/where.py "$@"
