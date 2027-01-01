# Prove a contract about a Wasm function

`wasm2lean prove contract` takes a compiled module and a contract that you wrote, and tries to prove
that the function keeps it. You write no proof. If the proof succeeds, Lean's kernel has checked it.

```sh
python3 -m wasm2lean prove contract bench/contracts/example/clamp.wasm bench/contracts/example
```

The first call builds the prover, which takes a few minutes. The example then takes about five seconds
and ends with `"label": "unconditional"`.

## What you write
A folder with two files, and a third if you like.

- `contract.json` names the function and its parameters:
  `{"id": "Clamp", "params": [{"name": "top", "kind": "u8"}, {"name": "b", "kind": "region"}], "returns": "u32"}`.
  A kind is `u8` to `u64`, `i8` to `i64`, or `region` for the address of some bytes. `returns` is one of the
  number kinds or `void`. The module must export the function as `cc2lean_<id>`, and the constant `__heap_base`
  (`wasm-ld --export=__heap_base`), above which your regions lie.
- `Contract.lean` holds `pre` (which inputs you intend), `post` (what must hold afterwards) and `witness` (one input that
  meets `pre`). Both are Boolean functions on lists of bytes and 64-bit numbers.
  [The example](../bench/contracts/example/Contract.lean) is 20 lines long. The few words it uses (`le`, `bytes`, `slice`,
  `splice`) are defined in [`CC2Lean.lean`](../bench/contracts/example/CC2Lean.lean).
- `samples.py` may give intended inputs. If the proof fails, the command changes them in search of an input that breaks the contract.

`pre` must fix the length of every region, as a number or in terms of the scalars.

## What a proof says
The theorem is `<id>.fulfilled` in the `Proof.lean` that the command writes. Its statement is `Fulfilled` in
`lean/Wasm2Lean/Contract/Witness.lean`, and says all of this:

1. The bytes of your file decode to the module in the theorem, the module has no start function, and the export has the function index in it.
2. The premises can be met: there is an instance ready for the call, with your `witness` in its memory.
3. For **every** input that meets `pre`, every place of the regions above `__heap_base` without overlap, and every host that
   leaves the module's function table as it is (`host.indirect = none`): the call returns without a trap, the result and the
   regions afterwards satisfy `post`, and nothing else changes. That covers globals, the size of the memory, and all bytes
   outside the regions. The only exception is a list of ranges below `__heap_base`, the module's own stack and static
   variables. The theorem names them, and the report lists them under `written`.

The proof uses Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`. No compiled code has to be trusted for it.

### Start values: is it about every call or only the first?
A static variable, a table or a global has a start value in the file, but an earlier call or the host can change it. The prover
first tries to prove the contract for **any** contents of the data segments and any values of the mutable globals. When
the outcome of the run depends on one of them, the theorem gets it as a premise. Data that only chooses the way to the same outcome needs none: a loop
over a text whose end is ensured by a byte that the function has set, for example. The report lists these under `premises`:

- **The data segments hold the bytes of the file.** This makes the label `start-data`, even when they hold only constant tables:
  Wasm has no read-only memory, and a host can write to an exported memory. The one exception is a module that has no
  instruction to write memory and doesn't share its memory with the host.
- **Another global holds its start value.** This makes the label `conditional`.
- **The stack pointer holds its start value.** The label can stay `unconditional`, and the premise is in the report. A global counts as a stack
  pointer only if nothing outside the module can write it, the module imports no function, and every function of the module that sets it puts it back on every path on which it
  returns. An import can call back while the pointer is lower, and the check does not follow that call, so it refuses the exemption. A call that ended in a trap may have left it lower. Then use a new instance.

### The class `start-data`
A theorem in this class has the statement of an `unconditional` one and exactly one more premise: every active data segment holds the bytes of the
file when the call begins. The premise comes from the module alone and is the same for every function in it. The separate check accepts no other
in this class. Any other global, or a function table that the module or the host can change, makes the label `conditional`. So does a data segment
whose address is not a constant, because the premise says nothing about it. The report then says why under `not_start_data`, for example
`global 1 is not part of the fixed premise`. The start value of a stack pointer is not part of the class: it is a condition on every
entry. Unconditional Wasm rows assume one stack-pointer value. 11 of 24 unconditional rows assume that.

- It covers a call while the module's initialised memory is as in the file. A program that has changed that memory is outside the theorem, and the
  function itself may change it: compare `written` with the data segments.
- Nothing checks that a caller establishes the premise, and one function may change memory that the proof of another assumes.
- **On Wasm the premise also covers constant tables, because Wasm has no read-only memory.** A compiler for another machine can put them where
  nothing writes. So the class is weaker evidence here than a class of the same name is there.
- **Memory that merely starts at zero is not part of the premise.** A module doesn't say where its zeroed variables end and its stack begins.

A scorecard of `bench/contracts/results.py` gives the numbers of `unconditional` and `start-data` apart and never adds them. It doesn't count `conditional`.
The class was adopted on 31 December 2026 (scorecard 1.1), after development results had been seen.

### What else it assumes
- The caller passes regions that lie inside the memory, above `__heap_base`, and do not overlap.
- Memory that starts at zero may hold anything, so the theorem says nothing about functions that rely on zeros there.
- The model of Wasm in this repository describes your engine. `bench/contracts/agree.py` compares it with Node on samples; that is a test.
- Your contract says what you mean. The proof says nothing about what `pre` leaves out.

### Who decides the label
`Contract.lean` is a Lean file, and such a file can change the meaning of what comes after it. So the label doesn't come from the
file with the proof. A second process (`lean/CheckContract.lean`) reads the compiled theorem without loading the contract's syntax, and has the
kernel check it again. It decodes your `.wasm` itself, reads `contract.json`, and compares the theorem's exact type with what these say.
It also collects the axioms. If anything differs, there is no proof. Lean runs the contract file as a program, so use only contract files that you would run.

## When the code breaks the contract
If you gave no input yourself and no proof is found, the command looks for an input that meets `pre` and breaks `post`. For such an input Lean then proves
that the function does **not** keep the contract. You can also give the input yourself: the environment variable
`CC2LEAN_COUNTEREXAMPLES` names a JSON file of the form `{"Clamp": {"scalars": [9], "regions": [[1, 9, 10, 200]]}}`, with the scalars
as numbers and each region as its bytes. A given input goes to Lean before any proof attempt and needs no search and no Node: if
Lean refutes the contract from it, there is no proof to look for. If Lean does not, the input decides nothing and the proof is tried.

### One time limit for everything
`--timeout` (300 seconds by default) is for all that is done for a function together, in this order:

1. the refutation from a given input, if there is one;
2. the proof attempt, with all that is left. Without a given input that is the whole limit;
3. if the attempt ends without a proof before the limit, the search for a counterexample with what is left;
4. the refutation from the input that the search found, with what is left after that.

The separate check of a proof or a refutation is inside the limit too, and so are compiling the contract and decoding the module. A stage that
has nothing left does not run. So a contract that is false can end as `inconclusive` because the proof attempt used up the time; a given input
avoids that. A given input is yours: how you came by it is not on this clock, so say so when you publish the time. An input
that the command searches for is on the clock. The samples of the contract are not run before the proof, because that would cost every proved function
time. The report has the seconds of each stage under `stages` (`refute`, `prove`, `check`, `search`, and `prepare` for the rest), their sum under
`together`, and the largest memory use of a Lean process under `peak_mb`. `seconds` is the proof attempt with its check, or the sum if the
contract is contradicted. `bench/contracts/run.py` writes the same fields into the rows of a cohort, and a scorecard
of `bench/contracts/results.py` lists the functions that were refuted from a given input under `given_inputs`.

### What a refutation says
There are two theorems in the `Proof.lean` of the folder `search/refute`, with their statements in `lean/Wasm2Lean/Contract/Refuted.lean`.
The separate check requires both.

**`<id>.breaks`: the function gives a wrong result.** Its statement is `Breaks`: the bytes of your file decode to the module in the theorem,
the module has no start function, and the export has the function index in it. And there are an input that meets `pre`, with scalars that fit their
types and as many regions as `contract.json` lists, a new instance (every global at its start value, the data segments and otherwise zeros below
`__heap_base`, whole pages; whether they are at least as many as the module declares is not said) and places for the regions, such that the call returns and `post` is **false** of the result and the regions
afterwards. This is what `"lean_refuted": true` stands for. The input itself is in the proof, not in the statement.

**`<id>.refuted`: no proof of the contract can exist.** It follows from the first (`Breaks.refuted`). Its statement is `Refuted`:

1. The bytes of your file decode to the module in the theorem, the module has no start function, and the export has the function
   index in it. These are the first parts of a proof, word for word.
2. `∀ A own, ¬ Holds m f hb A own pk ret pre post`. `Holds` is the statement of point 3 above. A proof may choose what it assumes about
   start values (`A`) and which parts of the module's own memory it leaves open (`own`). The refutation says that no choice helps.

So no theorem `<id>.fulfilled` can be true for this file and this contract. The statement is not `¬ Fulfilled …`: that would also be true
of a file that does not decode or exports another function, and would say nothing about the code.

`Refuted` alone would say too little for a label: it is also true when an admitted call traps, does not return, or changes memory that `Holds`
protects, although no result is wrong. So the check refuses a file with `<id>.refuted` and without `<id>.breaks`.

`Holds` says: for every admitted call there is a bound from which on every fuel gives the same return with `post` true. Its negation is
proved from that sentence itself, not from one run with one fuel value. The proof (`Breaks.refuted`) takes one admitted call: your input, a
host that offers nothing, and a **new instance** with whole pages of memory, every global and data segment at its start value and the
regions behind `__heap_base`. On this call Lean proves that the function returns from some bound on with a result and regions on which
`post` is false. If the contract held, the same call would return from some bound on with `post` true. At the larger of the two bounds
both are the same run, and the regions afterwards are fixed by the memory. The theorem `input_ok` beside it states that the input meets
`pre`, that every scalar fits its type and that the regions fit into a memory.

### How it is proved, and how far that goes
Lean's kernel runs the function on the input, with the executor that it uses for every case of a proof (`runF`), and then computes
your `post` on the outcome. Nothing is searched in Lean. No `native_decide`, no `bv_decide`, the three standard axioms only.
The separate check accepts a refutation the way it accepts a proof (`lean --run CheckContract.lean … refuted`): it compares the exact types
of `<id>.breaks` and `<id>.refuted` with `Breaks` and `Refuted` of the file's bytes, the export and `contract.json`, has the kernel check every constant again and collects the axioms.
It refuses a refutation of a true contract, one whose input does not meet `pre`, one for other bytes, and one
without `<id>.breaks`; `bench/test_contract.py` tests all four. The commands build the prover and the check from their sources before they start, so that
an updated checkout doesn't go on with an older check.

The whole run is one computation of the kernel. Measured on `bench/contracts/example-loop` (byte loops, a call, a stack frame), with
both processes: 3,175 instructions take 6 s and 1.8 GB, 12,583 take 13 s and 2.6 GB, and 50,215 need more than the 5.5 GB that the
check may use, so that refutation is not accepted. About 1.5 GB of this is the library itself. A run can be cut into pieces that are
checked one by one; that is not built.

A refutation is **not** found when
- the run ends in a trap, calls an import, or uses an instruction or an address that the executor does not follow. A trap does break the
  contract, but the executor's theorem says nothing at such an end;
- the run depends on where the regions lie or on memory that neither the contract nor the file fixes. The proof would then have to cover
  every placement, not one;
- the kernel cannot compute `pre` or `post` on the input (a contract that uses well-founded recursion, for example);
- the run does not fit into the memory limit, as above.

Then the label is still `contradicted` if Node and the Lean model agree on the input, and the report says `"lean_refuted": false` with the cause.

## What the labels mean
| Label | Meaning |
|---|---|
| `unconditional` | Proved for every call, as described above. `premises` is empty or names the stack pointer |
| `start-data` | Proved for every call that finds the module's data segments as in the file, so surely for the first call of a new instance. The only other possible premise is the stack pointer's |
| `conditional` | Proved, but under another premise, listed under `premises`; `not_start_data` says what keeps it out of `start-data`. It surely holds for the first call of a new instance |
| `contradicted` | An input meets `pre` and breaks `post` in a new instance. With `"lean_refuted": true` Lean has proved the negation of the contract and the separate check has accepted it (`refute_seconds`, `refute_rss_mb`). Otherwise Node and the Lean model both show it, and nothing is proved. `confirmed_by` lists which. The input is in the report |
| `inconclusive` | Neither a proof nor a counterexample within the limits. This says nothing about the function |
| `unsupported` | The module can't be imported, has a start function, or doesn't export `cc2lean_<id>` or the constant `__heap_base` |

The exit status is 0 only for `unconditional`.

## What it can and can't do
It runs the function on unknown inputs and splits them into cases until no loop count and no address is unknown. That works
for functions whose lengths have a small bound (at most 256 bytes in what is proved so far, mostly under 100), and for arithmetic with shifts, masks, carries,
products by constants and divisions, including a division by an unknown.

A constant table read at an unknown index is one term, not a case for each index, if the index has more than 32 values, its bound follows from the form of
the address, and the run has written nothing to the table. A postcondition over such a read is checked for all inputs at once by a truth table with a bit for every
input (`Contract/Truth.lean`, from ARM2Lean), up to 24 input bits. Such a proof needs the data segment, so its label is `start-data`.
[`bench/contracts/example-table`](../bench/contracts/example-table) looks up the side of the largest square that fits into an area. A loop that waits until a counter meets an input is run once, with one
exit for each round, up to 320 rounds.

It usually fails on these:
- two or more lengths that vary independently, where the number of cases is the product, unless the next section applies
- one length with many values, when every case is slow
- lists, trees and other linked data
- tables read at a place that depends on the input, outside what the two parts on tables cover
- loops with nonlinear arithmetic in every round
- floating-point arithmetic, imported functions and `memory.grow`

### Tables in stages, and tables at an index of many bits
A table often holds only part of its index's range, or the place in one table comes from an entry of another, as in `picture[drawn[line] * 520 + column]`. Such a
run can go on under the condition that the index is at most what the data segment allows (`Lay.tabG`). The proof must then show that the condition cannot fail:
from the comparisons on the path, the operations in the index, and the largest entry of the tables before it. The label is `start-data`, with the premise it always has.

This is used when an input in the address has no upper bound of 2,000 or less among the facts about the arguments, and then:
- The cases come first if at most 2,000 values of each input reach these reads, by the bounds that the comparisons on the path and the precondition give. So a
  ten-byte table read only for `x < 10` goes by cases, and so does a large table at an index below another argument that is at most 20.
- In the attempt for any contents of the data, the cases also come first unless one of them, tried on its own, turns out to need the start
  data (at most 16 trial cases and 10 seconds). A trial case that runs out of this
  time is no answer, and the cases come first. A table whose
  value does not matter for the result therefore keeps the label `unconditional` where the cases prove it.
- If the cases fail, the tables are tried with the start data.

With more values, the tables come first in the attempt from the start data, and the cases follow if they fail.

The value is compared with the contract for all inputs at once by the block rule (`Contract/Blocks.lean`, `blockVals` in `Contract/TruthTac.lean`, from ARM2Lean).
Inside a block of consecutive inputs the index runs through consecutive entries, so the kernel compares stretches of the table and not single inputs. This needs
- one input, with at most 22 bits after the comparisons on the path;
- an index that is linear in the low bits of the input and in the entry of at most one table before it. More tables may follow, at any function of that entry;
- a contract made of comparisons with numbers, sums, and divisions and remainders by powers of two. Each range that it lists costs memory: about 400 ranges
  over 21 bits took 2.7 GB. Several thousand do not fit, unless they are sorted runs as in the next section.

For inputs outside the ranges, the contract is evaluated from the bounds of the input. [`bench/contracts/example-stages`](../bench/contracts/example-stages) is an example with two tables, and
`bench/test_tables.py` has contracts and modules that must be refused, and two that must stay `unconditional`.

### Contracts with thousands of sorted runs
A contract may give a number by a list of runs `(start, value)`, where a run lasts until the next one starts. With at least 256 runs the whole list is read as one step
function (`Contract/Runs.lean`, one text with ARM2Lean): on the inputs of a run every bit of the number is constant, and the kernel checks that for 128 runs at a time.
Two forms are recognised, with the starts in increasing order in the list:
- the fold `runs.foldl (fun k r => if r.1 ≤ x then r.2 else k) d`, also with `if x < r.1 then k else r.2`;
- the search from the end, `((runs.reverse.find? fun r => decide (r.1 ≤ x)).map Prod.snd).getD d`.

A recursive function of your own over the list, or a count of the starts, is not recognised.
Where the list is no step function of the input itself, for instance because it is a fold at `x / 2` or because a run starts above every input that reaches the table, each run is compared on its own, as in a list of fewer than
256 runs.

If the postcondition is more than an equation of numbers, as with bytes in an output region, one value read from a table is compared with the number of the contract for all inputs
(`cutProve` in `Contract/TruthTac.lean`), and the rest is checked for each value that it can have, at most 4,096. This requires that all input reaches the result through that one
value: a function that stores the low bits of its argument beside it stays `inconclusive`. This attempt comes after the block rule has failed, so what that proves does not change.

[`bench/contracts/example-runs`](../bench/contracts/example-runs) has functions with 300 and 1,500 runs and one with 3,000 runs beyond this limit, and `bench/test_runs.py` the
contracts, among them false ones.

From 8,192 bytes of data segments on, the facts about them come from the blocks of the file (`Contract/BigData.lean`). Computing them byte by byte takes the
kernel a time that grows with the square of the size.

### Loops of any length
One run for all lengths at once is tried, once, in three situations: the cases are too many (more than about 2,000, with the ends of each run counted), they are so slow that
the current split would end after a third of the time limit, or their proof has failed. If the attempt fails, the cases go on where they were. It proves a loop by induction over
its iterations (`Contract/Loop.lean`, `WI.loop`; the tactic is `Contract/LoopTac.lean`). [`bench/contracts/example-lengths`](../bench/contracts/example-lengths)
has functions with lengths of thousands of values, or of any value that fits into the memory, and `bench/test_loops.py` their contracts. A loop is covered if
- every local that lasts from one iteration to the next grows or shrinks by a constant, or is a function of the iteration (a byte read ahead);
- the iterations store bytes one next to the other, upwards, in one or more places, and each byte is a function of the iteration and of what was in memory before the loop;
- a condition bounds the number of iterations: a comparison that is linear in the iteration, with step 1, or the test of a byte against a mark whose first place
  the precondition names (`p.idxOf 10 < p.length` for "there is a line end");
- the body has no call and no other loop.

Outside the loops, calls are followed into the callee, also through the module's own fixed table when the entry is a number at that point of the run. A loop with a literal count of at
most 16 is unrolled. A constant text in the data segments can be read; the label is then `start-data`.

The shape is guessed from trial runs, which are thrown away. Then it is proved: the state after each iteration, that no address leaves the memory, and that the loop
ends. A wrong guess ends without a proof. Not covered: sums and checksums over a buffer, a scan for one of several marks, loops that store words or skip bytes, fills from the end downwards,
64-bit arithmetic other than moving values, and signed loads. The theorem and the separate check are the same as for
a proof by cases. A row has `"all_lengths": true` when a proof came about this way.

An attempt that fails costs up to 200 s in the first situation and 120 s in the second. So a function whose cases alone would have ended just within the limit can lose its proof to
a failing attempt; none of the development functions does. The attempt has limits on steps, case distinctions and unrolled rounds, but none on memory. A process that runs out of
memory gives no proof and no label.

What such a run can pass on its way, besides loops ([`blocks.c`](../bench/contracts/example-lengths/blocks.c), `bench/test_blocks.py`):
- **Calls through the function table.** A `call_indirect` is followed when the table is the module's own and fixed (`Module.staticTable`, and the host
  has none of its own: `host.indirect = none` is part of the statement) and the entry is a number at that point of the run (`WI.callInd`). The usual case is a
  function pointer that the same run stored in static memory and reads back: the run splits on the condition that chose the pointer, and on each side the
  entry is a literal. An entry that is an input or is read from memory nothing is known of ends the run ("a call through the table at a place that is
  not known"); for most values such a call traps, so a contract that allows them is false anyway.
- **Space from a pool.** A pointer that is a static address plus a count kept in memory, counts rounded up to a power of two (`(n + 3) & -4`), and a
  copy whose length is the smaller of two inputs are ordinary linear arithmetic for the run, with one case for each side of a comparison.
- **Loops with a literal count** of at most 16 iterations (the four bytes of a word) are unrolled, and those of at most 40 if no summary is found.
- **Words kept in static memory across a loop** are read back if the loop provably stores elsewhere.

The theorem is about the module, not about C: a copy that runs past a static buffer into unused memory of the module's own part is a store like any
other, and the theorem names the range (`written`). A copy that can reach the caller's buffers, or read behind its source, is not proved.

The run for all lengths starts when the splits of the cases, counted with the ends of each run, pass about 2,000, when a split is so slow that it
would take more than a third of the time, or when the cases have failed. If it fails, the cases go on where they were. Known weak points: where the run
finds no summary for a loop and cannot give up early, it can use much memory before it ends (measured: 5.8 GB after 111 s on a copy inside one buffer
whose source and destination may overlap, `test_overlap`, and the same on a copy that may reach the caller's buffers, `test_into_the_regions`); a
process that runs out of memory cannot go back to the cases. Such a function gets no proof and no label; nothing wrong is accepted.

### Loops that end when a test succeeds
Some loops repeat a step until a test on the state succeeds, and only the precondition says that this happens within so many rounds. The proof by cases follows them round by round, but
where the new state uses the old one several times, its terms grow by a factor with every round and the search does not end. For these there is a run by rounds
(`Contract/Names.lean`, `Contract/Rounds.lean`, and the field `walk` in `Contract/LoopTac.lean`):
- Every computed word gets a name: a new number with a bound and one equation over earlier names. A round is then a short list of equations, whatever came before it.
- The contract is not unfolded. It is evaluated along the path, outermost condition first, and only as far as the conditions of the path decide it. A number of the contract is replaced
  by the name of a value of the code that is equal on eight made-up inputs, after the equation is proved: as a closed theorem about one round, which later rounds and all exits use again.
- At the head of each round the precondition is evaluated one round further. When it becomes false, the bound is reached and the path ends.

Only a contract whose precondition uses a recursive definition of its own can bound such a loop, so only there is this run tried. For those contracts the cases come first, with a budget of 40 seconds and
3,000 MB; then one run by rounds of at most 60 seconds; if that fails, the cases again with all the time that is left. There is one exception to this order: the search for the cases cannot be
interrupted, so where the size of its conditions predicts more than about 4 million nodes at its next stage, the run by rounds starts at that point, and the search goes on if it fails.
For all other contracts nothing changes.

[`bench/contracts/example-rounds`](../bench/contracts/example-rounds) has functions of this kind, and `bench/test_rounds.py` their contracts. Limits:
- divisions by unknowns, signed 64-bit comparisons, signed loads and memory that is copied or filled in one instruction stop the run;
- a loop may take 40 rounds, and each two-sided branch in it doubles the paths; a `select`, which the compiler prefers for short branches, does not;
- an equation must follow by linear arithmetic from the operations of the code, one by one: a product of two unknowns, or the high word of a product in the middle of a longer sum, may stay open;
- a table in the data segments is read a byte at a time at an index with a bound of at most 4,096; the label is then `start-data`.

On the 50 development functions of the shared cohort, the results and the causes of failure are in
[`bench/contracts/PLAN.md`](../bench/contracts/PLAN.md) and `bench/contracts/wasm-dev.json`.

## Options
`--timeout SECONDS` (default 300, for all stages together), `--no-search` (no counterexamples), `-d DIR` (where the Lean files go), `--report FILE`,
`--kit FILE` (another `CC2Lean.lean`), `-v` (the prover's log). The proof uses up to two cores and 6 GB of memory.
`CC2LEAN_COUNTEREXAMPLES=FILE` gives inputs that break contracts, by contract id.
