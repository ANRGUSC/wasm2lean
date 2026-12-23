# f18 command-construction checkpoint

The exact canonical f18 call at stack pointer 982368, result address
982688, fuel 92 visits 228 invocations (1433 equation segments) and reads
2202 initial bytes. `guest_command_data_lean.py` verifies the candidate
against the full V8 before/after memory at byte offset 0x954 and proposes a
balanced memory certificate, with the one stdout fdstat import represented
by its three 64-bit writes. The proposal is deliberately not an f18
execution theorem.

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

The data-only path generator produced eleven modules. At the checkpoint
the path declaration and data parts 0–6 checked, but part 7 was killed by
the available resource limit on two attempts; the full data certificate
has **not** checked. The independent replay acceptance gate is unchanged.
The experimental standalone script
`check-command-data.sh WASM FRAMES EXISTING_LIFT OUT` builds and audits this
data certificate only if it completes. It cannot establish f18's
continuation equations even on success.

The differential candidate indicates 1183/1402 f26 seed bytes agree
directly with known f18 output bytes; 256/265 residual cleanup words agree
directly with known f18 output words. The other nine residual words consist
of two caller descriptor writes, five static words covered by the
additional static seed above, and two allocator headers recreated by
reserveName. These counts are observations, not proof that f18 executes
the proposed path or that the caller setup transports those words.

Remaining tasks: complete memory certificate checking, exact guest
continuation proofs (including the single f774 event), derive the dynamic
f18 input footprint from the locale and dispatch state, and bridge the
command output through caller setup to the parser and cleanup seeds.
