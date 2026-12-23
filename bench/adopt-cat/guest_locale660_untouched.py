#!/usr/bin/env python3
"""Emit bounded kernel checks of the canonical locale path's untouched ranges.

Run after guest_locale660_lean.py, passing the generated directory. The
result depends on the exact generated path definitions, not execution proofs.
"""
from pathlib import Path
from functools import lru_cache
import re
import sys
if len(sys.argv)!=2:
    raise SystemExit("usage: guest_locale660_untouched.py GENERATED_DIRECTORY")
src=Path(sys.argv[1])
refs=re.compile(r'\bt\d+\w*\b')
defs={}
for p in src.glob('CatLocale660PathsPart*.lean'):
 for line in p.read_text().splitlines():
  if line.startswith('def t'):
   name,expr=line[4:].split(' : Path := '); defs[name]=expr
@lru_cache(None)
def size(e):
 return len(e)+sum(size(defs[r]) for r in refs.findall(e))
def split(e):
 e=e.strip();e=e[1:-1] if e.startswith('(') else e
 assert e.startswith('.seq '),e[:100]
 s=e[5:]; level=0
 for ix,c in enumerate(s):
  if c=='(':level+=1
  elif c==')':level-=1
  elif c==' ' and level==0:return s[:ix],s[ix+1:]
 raise ValueError(s)
lines=[]; nodes={}
THRESHOLD=10000
def prove(e):
 if e in nodes:return nodes[e]
 if size(e)<THRESHOLD or (e not in defs and not e.lstrip('(').startswith('.seq ')):
  result='krfl%'
 elif e in defs:
  result=prove(defs[e])
 else:
  a,b=split(e)
  l=prove(a);r=prove(b)
  result=f'CatGrowingUntouched.join ranges {a} {b} {l} {r}'
 name=f'c{len(lines)}';lines.append(f'theorem {name} : CatGrowingUntouched.check ranges {e if e in defs or e.startswith("(") else "("+e+")"} = true := {result}')
 nodes[e]=name
 return name
root=prove('t0')
print('defined',len(defs),'size',size('t0'),'proofs',len(lines))
s='''import CatLocale660Paths
import CatGrowingUntouched
open Wasm2Lean CatGrowingTrace CatLocale660Paths
namespace CatLocale660TailUntouched
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def ranges : CatGrowingUntouched.Ranges := [(1047800,1047820),(1047856,1047865),(1047868,1047876),(1048288,1048380),(1623456,1623464),(1623652,1623656),(1623952,1623956),(1624796,1624800),(1048576,1623402),(1623796,1623797),(1624504,1624508),(0,982068),(1623408,1623412),(1623420,1623421),(1623428,1623437),(1623660,1623664),(1623728,1623729),(1623964,1623965),(1624016,1624020),(1624720,1624723),(1624740,1624748),(1624668,1624672),(1676208,1676220),(1677616,1677628),(1678112,1678124),(1623768,1623769),(1623752,1623760),(1623968,1623972),(1624684,1624688)]
'''
s+='\n'.join(lines)+f'\ntheorem verified : CatGrowingUntouched.check ranges t0 = true := {root}\n'
s+='''theorem preserve (m : Mem) (i : Nat) (h : CatGrowingUntouched.Contains ranges i) : (t0.effect m).byte i = m.byte i := CatGrowingUntouched.preserve ranges t0 m i verified h
#print axioms verified
#print axioms preserve
end CatLocale660TailUntouched
'''
(src/'CatLocale660TailUntouched.lean').write_text(s)
