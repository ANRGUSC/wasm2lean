"""Generate three simple, fully enumerated Wasm loops for high-arity controls."""
from pathlib import Path
import hashlib
import sys

def u(n):
    out = bytearray()
    while n >= 128:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return bytes(out)

def sec(n, p):
    return bytes([n]) + u(len(p)) + p

def module(order, mutant=False):
    get = lambda i: b"\x20" + u(order[i])
    put = lambda i: b"\x21" + u(order[i])
    code = b"\x01\x08\x7f"  # one local declaration, eight i32 locals
    for i in range(1, 9):
        code += b"\x41" + u(i) + put(i)
    code += b"\x02\x40\x03\x40" + get(0) + b"\x45\x0d\x01"
    for i in range(1, 9):
        code += get(i)
        for _ in range(i):
            code += get(i) + (b"\x6b" if mutant and i == 2 else b"\x6a")
        code += put(i)
    code += get(0) + b"\x41\x01\x6b" + put(0) + b"\x0c\x00\x0b\x0b"
    code += get(1)
    for i in range(2, 9):
        code += get(i) + b"\x6a"
    code += b"\x0b"
    return (b"\0asm\x01\0\0\0" + sec(1,b"\x01\x60\x01\x7f\x01\x7f") +
            sec(3,b"\x01\x00") + sec(7,b"\x01\x03run\x00\x00") +
            sec(10,b"\x01" + u(len(code)) + code))

if __name__ == "__main__":
    d = Path(sys.argv[1]); d.mkdir(parents=True, exist_ok=True)
    for name, order, changed in (
        ("WideA", tuple(range(9)), False),
        ("WideB", (0, 8, 7, 6, 5, 4, 3, 2, 1), False),
        ("WideChanged", (0, 8, 7, 6, 5, 4, 3, 2, 1), True),
    ):
        b=module(order,changed)
        (d/(name+".wasm")).write_bytes(b)
        print(name, hashlib.sha256(b).hexdigest())
