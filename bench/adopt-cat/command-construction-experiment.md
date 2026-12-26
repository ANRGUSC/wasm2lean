# Exact f18 command-construction checkpoint

The exact canonical f18 call at stack pointer 982368, result address
982688, fuel 92 visits 228 invocations (1433 equation segments) and reads
2202 initial bytes. `guest_command_data_lean.py` verifies the candidate
against the full V8 before/after memory at byte offset 0x954 and proposes a
balanced memory certificate, with the one stdout fdstat import represented
by its three 64-bit writes. The data proposal is checked separately from the exact continuation
proof; the host event is never inferred from the memory certificate.

Independent checked results on the pinned toolchain:

* `CatCommandFdstat.stdout` proves exactly the imported stdout fdstat
  transition (including host trace and the three guest-width writes).
* `CatCommandFdstat.call` proves the f774 wrapper from the exact binary's
  decoded body and the above host lemma.
* `CatCommandParserStatic.models` derives 197 static bytes at the earlier
  actual startup boundary (177 parser-only static bytes, 20 residual
  static bytes in five words), from the decoded data segment.

Each theorem's printed axiom set is contained in the project's standard
kernel allowance.

The full data-only certificate now checks. A resource failure at a
1244-byte copy was removed by checking its source word in chunks of at
most 32 bytes, then proving that the joined source word equals the
original whole-copy value (`CatCopyChunks.readJoinTo` and `applyCopy`).
This divides the proof, not the semantics of the overlapping-safe
Wasm copy. All 12 data modules checked on the pinned toolchain and
`CatCommandConstructionData.verified` has only standard permitted axioms.
The standalone `check-command-data.sh WASM FRAMES EXISTING_LIFT OUT`
reproduces the data certificate and audits it; it does not establish
f18's continuation equations by itself. The separately generated
`guest_command_execution_lean.py` proof checks all 40 supplemental exact
function bodies, all 20 continuation proof parts, four root subtrees and
the final `CatCommandExecution.run0`, `run_model`, and `run_stable`.
The latter theorems establish the exact f18 normal return and stdout
fdstat trace, conditional on the initial 2202-byte footprint and the
26-page memory size, for all budgets at least 92. The import proof is
discharged by the independent checked `CatCommandProbe.call` lemma,
not by the evaluator or a host assumption.

Canonical replay registers the exact data and execution inventories,
including every supplemental body, root subtree, and final theorem.
No whole-command claim follows yet: the footprint must still be derived
from actual locale, allocator, and caller transitions.

`CatCommandConstructionReadback` additionally checks the six immediate
command metadata words and the untouched caller stack, argv, old vector,
static, and exit status regions. It derives the complete stdout writer
record from the modeled f18 output and two untouched flag/thread words
supplied on entry. These symbolic-memory consequences can now be applied to the exact
f18 invocation given its certified initial seed.

The differential candidate indicates 1183/1402 f26 seed bytes agree
directly with known f18 output bytes; 256/265 residual cleanup words agree
directly with known f18 output words. The other nine residual words consist
of two caller descriptor writes, five static words covered by the
additional static seed above, and two allocator headers recreated by
reserveName. These counts are observations, not proof that caller setup transports
those words or that the actual startup state supplies the f18 seed.

Remaining tasks: derive the dynamic f18 input footprint from the locale
and dispatch state, and bridge the exact command output through caller
setup to the parser and cleanup seeds.
