import Wasm2Lean.Contract.Check
/-! The separate check of `wasm2lean prove contract`; what it does is written in `Wasm2Lean/Contract/Check.lean`. -/
def main (args : List String) : IO UInt32 := Wasm2Lean.Contract.Check.main args
