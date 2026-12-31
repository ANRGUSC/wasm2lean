#!/bin/bash
# scratch/blocks_trace.sh MODE NAME: see blocks_trace.py
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
python3 scratch/blocks_trace.py "$@"
