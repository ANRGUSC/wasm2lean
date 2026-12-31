#!/bin/bash
# scratch/uses.sh ID...: see uses.py
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
python3 scratch/uses.py "$@"
