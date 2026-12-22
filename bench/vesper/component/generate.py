"""Emit the exact pinned component as a segmented byte literal and Lean proof.

Usage: python generate.py DIR > Component.lean
Requires the four --keep-custom --split proofs named Core0 through Core3.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from extract import CORES, SHA256, checked


def sections(data):
    if data[:8] != bytes.fromhex('0061736d0d000100'):
        raise ValueError('bad component header')
    start = 8
    while start < len(data):
        size = 0
        for shift in range(0, 35, 7):
            pos = start + 1 + shift // 7
            byte = data[pos]
            size |= (byte & 127) << shift
            if byte < 128:
                break
        else:
            raise ValueError('unterminated component section length')
        offset = pos + 1
        end = offset + size
        if end > len(data):
            raise ValueError('truncated payload')
        yield data[start], data[start+1:offset], offset, data[offset:end]
        start = end


def literal(data):
    # Same little-endian block tree as Wasm2Lean.Decode.File.
    chunks = [data[j:j+256] for j in range(0, len(data), 256)] or [b'']
    depth = (len(chunks)-1).bit_length()
    level = [f'(.leaf {hex(int.from_bytes(b, "little"))})' for b in chunks]
    level += ['(.leaf 0)'] * (2**depth - len(level))
    for _ in range(depth):
        level = [f'(.node {a} {b})' for a, b in zip(level[::2], level[1::2])]
    return f'⟨{level[0]}, {depth}, {len(data)}⟩'


def render(root):
    data = checked((root / 'checker.wasm').read_bytes(), SHA256)
    pieces = []
    rebuilt = bytearray(data[:8])
    core = 0
    for tag, size, offset, body in sections(data):
        if tag == 1:
            start, n, digest = CORES[core]
            if (offset, len(body)) != (start, n):
                raise ValueError(f'unexpected core {core} layout')
            payload = checked((root / f'core{core}.wasm').read_bytes(), digest)
            expr = f'Core{core}.file'
            core += 1
        else:
            payload = body
            expr = literal(body)
        pieces.append(f'⟨{tag}, {list(size)}, {expr}⟩')
        rebuilt.extend(bytes([tag]) + size + payload)
    if core != len(CORES) or rebuilt != data:
        raise ValueError('component reconstruction failed')
    print('import Route')
    for n in range(core):
        print(f'import Core{n}.Blob')
    print('''
namespace VesperRoute
open Wasm2Lean Wasm2Lean.Decode
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
set_option linter.all false
def enclosed : List Chunk := [''' + ',\n'.join(pieces) + ''']
def componentBytes := header ++ code enclosed

theorem lengths : enclosed.all Chunk.valid = true := krfl%
theorem payloads : (cores enclosed).map File.bytes =
    [Core0.bytes, Core1.bytes, Core2.bytes, Core3.bytes] := krfl%

theorem framing : Frames (code enclosed)
    [Core0.bytes, Core1.bytes, Core2.bytes, Core3.bytes] := by
  rw [← payloads]
  exact frames lengths

theorem route_checked : binding enclosed = true := krfl%
theorem check_export : coreBinding Core0.file = true := krfl%

theorem pinned_layout :
    ∃ cs, componentBytes = header ++ code cs ∧
      Frames (code cs) [Core0.bytes, Core1.bytes, Core2.bytes, Core3.bytes] ∧
      binding cs = true ∧ coreBinding Core0.file = true :=
  ⟨enclosed, rfl, framing, route_checked, check_export⟩

#print axioms framing
#print axioms route_checked
#print axioms check_export
#print axioms pinned_layout
end VesperRoute''')
    return len(pieces)


if __name__ == '__main__':
    render(Path(sys.argv[1]))
