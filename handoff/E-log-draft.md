## Workstream E: what was done

### The commands

    wasm2lean prove no-trap|terminates|frame|all FUNC module.wasm     (FUNC,FUNC or --exports: a table)
    wasm2lean equiv a.wasm b.wasm [--func NAME]

Both lift the module, let Lean certify it, and then ask Lean for the property. The Python
side (`wasm2lean/prove.py`, untrusted like the lifter) writes only the left-hand sides.
What a theorem says is computed by Lean (`w2l_summary`), and a property counts only if
Lean added the theorem and its axioms were printed and are the three standard ones, plus
at most `bv_decide`'s. A theorem that needed `bv_decide` is reported with its axioms and
counted apart, never as kernel-only. A proof that Lean admitted after an error carries
`sorryAx` and is reported as not proved.

For a function without loops whose callees have none, the node equations substitute into
one finite tree, and Lean derives

| theorem | statement |
|---|---|
| `fN.sx` | the function as one tree, frame traffic resolved |
| `fN.trapsx` | `FRes.isTrap (fN …) = <test>`: the exact trap condition; `false` when it never traps |
| `fN.oofx` | `FRes.isOof (fN …) = <test>`; `false`: the stated fuel is enough (the termination bound) |
| `fN.obsx` | what a caller observes: results, trap or exit code, host trace |
| `eqvK` | `(FRes.obs (A.f …) = FRes.obs (B.g …)) = True` for two builds, and `eqvK.holds` |
| `fN.frame` | the frame contract of workstream D, proved with the module |

When a test is not `false`, the equation still holds and the test is the residual goal:
the exact condition under which the function traps, printed by the command. When an
equivalence is not proved, the command prints the two trees and the case that stayed
open.

Equivalence is a case analysis directed by the two trees (a test both share is decided
once), and at the leaves: the same term, contradicting hypotheses (`omega` for numbers),
the same operations in another order (`ac_rfl`), or equal bit vectors (`bv_decide`, 20 s).

### Loops

Scope of this version: loops that are not nested, in a function that does not use the
memory, with loop-free callees. Lean computes the trap test of one iteration (`h.trap1`),
takes it as the candidate invariant and proves by induction on the loop fuel that no trap
follows where it is false (`fN.loop_nt`). When the test at entry is `false` the function
never traps (`fN.never_traps.holds`). Verdicts: proved, proved under a computed condition
(sufficient, not exact), not proved. Termination of loops is not attempted: the fuel
bound is stated for loop-free functions only.

The candidate is not always inductive. On the dev split 104 loops are in scope: 89 are
proved for all inputs, 3 under a condition, and 12 are not proved (`factorial`, `primes`
and `powmod` in optimised builds, where the trap test of iteration k+1 does not follow
from that of iteration k; the solver returns the counterexample to the induction step).

### What the first full run found, and the fixes (`c2-E-dev-01` to `c2-E-props-dev`)

The first run over the whole dev split proved 913 of 1,060 loop-free pairs (86.1%).
Causes of the open ones, by reading the open case Lean reports:

- `br_table` tests (`I32.isIdx v j`, defined through `toNat`) were opaque to the solver:
  now rewritten to `v == j` (`I32.isIdx_bv`). Sparse `switch` statements compiled to
  comparisons in one build and to a table jump in another are proved.
- `a % b` against `a - a / b * b` (clang with and without optimisation): SAT solving does
  not get through a 32-bit division in 20 s. Two lemmas (`sub_udiv_mul`, `sub_mul_udiv`)
  normalise the second form first.
- `a * b + (a ^ b)` against `b * a + (b ^ a)` in 64 bits: closed by `ac_rfl` before the
  solver is tried (and so kernel-only).
- A separation condition on a **constant** address was not recorded (the sum `1024 + 4`
  had been evaluated to a literal before the failure was logged), so the properties of a
  function that writes its frame and reads a static variable were not derived, and every
  pair with that build failed with it. Fixed in `w2l_omega`.

@@E_NUMBERS@@

### Not done in E

- Termination bounds for loops; summaries and exact trap conditions for functions with
  loops; loops that are nested or use the memory (331 + 86 loop functions of the dev
  split are out of scope for that reason); recursion; indirect calls; calls to imports.
- Equivalence of a function that reads compiler-placed static data: a dense `switch`
  compiled to a lookup table in the data segment against the same `switch` compiled to
  code, and a static variable that two compilers put at different addresses. Both need
  a hypothesis that ties the memory to the module's data segments; there is none yet.
- Equivalence where the two builds keep their state in different globals
  (AssemblyScript): no correspondence between globals is inferred.
- 64-bit multiplications that differ by more than reordering (`n * (n - 1) / 2` in two
  forms) and a shift against a multiplication inside an address.
- The loop-free target of 95% proved equivalent is not reached; see `bench/RESULTS.md`.
