"""Instructions on references, tables and segments (mirrors `TOp` in lean/Wasm2Lean/Basic.lean).

`table_op(ins, m)` maps a parsed instruction to (Lean term, parameter types, result types), or
None.  Untrusted, like everything in Python: the equations are checked against the semantics.
"""
REF = {0x70: 'funcref', 0x6F: 'externref'}


def table_op(ins, m):
    if ins[0] != 'other':
        return None
    opc, sub, i = ins[1], ins[2], ins[3]
    I = 'i32'

    def ty(t):
        ts = m.table_types
        return ts[t] if t < len(ts) else None
    if opc == 0x25: return ('(.tableGet %d)' % i[0], [I], [ty(i[0])])
    if opc == 0x26: return ('(.tableSet %d)' % i[0], [I, ty(i[0])], [])
    if opc != 0xFC: return None
    if sub == 8: return ('(.memoryInit %d)' % i[0], [I, I, I], [])
    if sub == 9: return ('(.dataDrop %d)' % i[0], [], [])
    if sub == 12: return ('(.tableInit %d %d)' % tuple(i), [I, I, I], [])
    if sub == 13: return ('(.elemDrop %d)' % i[0], [], [])
    if sub == 14: return ('(.tableCopy %d %d)' % tuple(i), [I, I, I], [])
    if sub == 15: return ('(.tableGrow %d)' % i[0], [ty(i[0]), I], [I])
    if sub == 16: return ('(.tableSize %d)' % i[0], [], [I])
    if sub == 17: return ('(.tableFill %d)' % i[0], [I, ty(i[0]), I], [])
    return None


def uses_tables(m, body):
    """`body` (a list of instructions) has an instruction that only the owner of the tables carries out"""
    todo = [body]
    while todo:
        for ins in todo.pop():
            if ins[0] in ('block', 'loop'): todo.append(ins[2])
            elif ins[0] == 'if': todo.append(ins[2]); todo.append(ins[3])
            elif table_op(ins, m) is not None: return True
    return False
