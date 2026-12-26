# What the WASI host means here

One page for every question about the host side: which functions of WASI preview 1 have a
meaning, what stays after a trap and after an exit, which theorems rest on which model, and
where the two reference runtimes answer something else.

References: Node 22 (`uvwasi`) and wasmtime 45, the versions that CI runs.

## Where the semantics is defined

| What | Where | Trusted |
|---|---|---|
| Outcome of any host call: `HRes`, and what the caller sees of it: `hostRes` | `lean/Wasm2Lean/Semantics.lean` | yes |
| The model of 34 functions, `Wasi.host` | `lean/Wasm2Lean/Wasi.lean` | for theorems that name it |
| All 46 functions, `WasiFull.host`, built on the state and the code of the first | `lean/Wasm2Lean/WasiFull.lean` | for theorems that name it |
| Host of a linked program: the rest of the program, and outside it a WASI host | `lean/Wasm2Lean/Link.lean` | for theorems about linked programs |
| Interface contract for *any* host: `Wasi.Contract`, `WasiFull.Contract` | `WasiContract.lean`, `WasiFullContract.lean` | no, proved |
| Valid program never reaches `invalid` | `SoundnessWasi.lean`, `SoundnessWasiFull.lean` | no, proved |
| The large model runs a program of the small one identically | `HostMap.lean`, `WasiFull.invoke_base` | no, proved |
| Reading a directory before a run, writing it after | `lean/Wasm2Lean/WasiSnapshot.lean` | no, runners only |

There is one definition of each call. `WasiFull` does not copy the 34 functions: where links,
times and access modes play no part it calls `Wasi.call`. The table of names in
`wasm2lean/lift.py` (`WASI_FNS`) is untrusted; Lean checks what the lifter concludes from it
(`Wasi.importsOK`).

**Why two models.** Proofs about whole commands (the `cat` proof of `bench/adopt-cat`) name
`Wasi.host` and take hours to check, so that file is left as it is. The runners `w2lwasi`
and `w2llink` use `WasiFull.host`; `--base` selects `Wasi.host`.

`WasiFull.host m nan strict rich` has two switches.

- `strict`: a refused call (a pointer outside the memory, a value outside an enumeration)
  traps, as in wasmtime. Otherwise it returns `EFAULT` or `EINVAL`, as in Node. A pointer that
  is not aligned is accepted under both settings; wasmtime traps on it.
- `rich` (the default): there are symbolic and hard links, file times and access modes. Without it the 34 functions are those of `Wasi`, unchanged. This is a theorem:
  `WasiFull.hcall_base` for one call and `WasiFull.invoke_base` for a whole run, whatever its
  outcome. With it, the two models differ on programs that only use the 34 functions, in the
  ways that the column `WasiFull` below lists.

## After a trap, and after an exit

| | Recoverable trap | `proc_exit` |
|---|---|---|
| Outcome | `FRes.trap st` | `FRes.exit code st` |
| Memory and globals | all writes up to the trap, by the program, its callees and the host | the same |
| Host state (output, files, descriptors, clock) | everything up to the trap | the same |
| Trace of host calls | includes the call that stopped, with result `none` | the same |
| The call that stops | a WASI call that traps has written nothing | `proc_exit` itself changes nothing |
| Linked instances | every running instance is written back, at every level | the same |
| Entering the instance again | the next invocation starts from `st` | possible in the semantics; the WASI application ABI does not do it, so only host state, trace and exit code are observed |

Nothing is rolled back in either case. The statements are `Wasi.hcall_contract` and
`WasiFull.hcall_contract` for a single call; the definitions are `hostRes` in
`Semantics.lean` and `back`, `outside` and `leave` in `Link.lean`. `bench/trap_store.py`
tests them on live instances in Node and wasmtime, and `bench/trap_mutants.py` checks that
the test notices 16 ways of getting them wrong. Both run on every push.

**What holds only for a successful return.** The stack-free summaries (`FRes.view` in
`Summary.lean`) state memory and globals for a return; for a trap or an exit they state the
host state and the trace only. The lifted equations, the frame contracts (`Frame.FSat`) and
the equality of the interpreters (`invoke_eq`) hold for all three outcomes.

## The 46 functions

*Modelled*: every outcome the model can observe is defined. *Partial*: the note says what is
missing. *Stub*: always answers with an error, for the reason given.

| Function | `Wasi` | `WasiFull` | Notes |
|---|---|---|---|
| `args_get`, `args_sizes_get` | modelled | same | |
| `environ_get`, `environ_sizes_get` | modelled | same | |
| `clock_res_get` | modelled | same | always 1 ns; real hosts differ |
| `clock_time_get` | modelled | same | one clock for all four ids; it advances 1 µs per reading |
| `random_get` | modelled | same | a fixed generator, not entropy |
| `sched_yield` | modelled | same | does nothing |
| `proc_exit` | modelled | same | any 32-bit code; see the disagreements |
| `proc_raise` | missing | stub: `ENOTSUP` | as wasmtime |
| `fd_advise`, `fd_sync`, `fd_datasync` | modelled | same | the arguments of `fd_advise` are not checked |
| `fd_allocate` | modelled | refuses a file not opened for writing | grows the file; no disk space is reserved |
| `fd_close`, `fd_renumber` | modelled | same | |
| `fd_fdstat_get` | partial: every right is reported | the access mode, the flags and the rights that wasmtime reports | rights are reported, not enforced |
| `fd_fdstat_set_flags` | partial: append only | all flags are kept; only append has an effect | |
| `fd_fdstat_set_rights` | missing | stub: `ENOTSUP` | as wasmtime |
| `fd_filestat_get`, `path_filestat_get` | partial: times are 0, one link, links unknown | times, number of names, links | device 0; the inode is the number of the file, 0 for every directory |
| `fd_filestat_set_size` | modelled | refuses a file not opened for writing | |
| `fd_filestat_set_times`, `path_filestat_set_times` | missing | modelled | |
| `fd_prestat_get`, `fd_prestat_dir_name` | partial | same | one preopened directory, descriptor 3 |
| `fd_read`, `fd_pread` | modelled | refuses a file not opened for reading | fills every buffer |
| `fd_write`, `fd_pwrite` | modelled | refuses a file not opened for writing; the file's times change | writes every buffer |
| `fd_seek`, `fd_tell` | modelled | same | |
| `fd_readdir` | partial: no `.` and `..` | begins with `.` and `..`; lists links | order: directories, files, further names, links |
| `path_create_directory`, `path_remove_directory` | modelled | paths are walked | |
| `path_open` | partial: rights and `lookupflags` are ignored | follows links or refuses them; access mode from the rights; a directory cannot be opened for writing | `O_NONBLOCK` and the sync flags are kept and have no effect |
| `path_rename`, `path_unlink_file` | modelled | also for links and further names | |
| `path_link` | missing | modelled | |
| `path_symlink`, `path_readlink` | missing | modelled | an absolute target is refused (`EPERM`) |
| `poll_oneoff` | missing | modelled | nothing blocks: descriptors are ready at once, otherwise the clock moves on to the first time that is due |
| `sock_accept`, `sock_recv`, `sock_send`, `sock_shutdown` | missing | stub: `ENOTSOCK`, or `EBADF` | a socket can only come from the embedder, and this one gives none |

A call of a missing function has the outcome `unsupported`. It is never guessed.

### Paths

- `Wasi` resolves a path by its text: `a/../b` is `b` even when `a` does not exist.
- `WasiFull` walks it: everything on the way has to be a directory or a link to one, `..`
  goes to the parent of where the walk is, and leaving the directory of the descriptor is
  `EPERM`. (`Wasi` only stops at the preopened directory, with `ENOTCAPABLE`.) A path that
  starts with `/`, is empty or contains a zero byte is refused.

### Limits of both models

- Files live in memory. Growth beyond 16 MiB per file is `EFBIG`
  (`State.maxFileAllocationBytes`). There are no disk-full or permission errors.
- File times are close to those of a real system, not equal: reading a file does not change its
  access time, renaming does not change the change time of what is renamed, and a call that sets
  times with `flags = 0` moves the change time (it does not under wasmtime). The random programs
  below do not compare times.
- One program runs at a time; no other process changes the files.
- The snapshot follows symbolic links of the host, so a link in the directory given to
  `--dir` appears as what it points to.
- WASI 0.2 and 0.3 and the Component Model are outside.

## Which theorems depend on what

| Theorem | Assumes about the host |
|---|---|
| Lifted equations `fN.eq`, `invoke_eq`, `Frame.sound`, linking equations | nothing: any host |
| `wasi.frame` (frame contracts of a WASI module) | the host satisfies `Wasi.Contract` |
| `Wasi.host_contract`, `WasiFull.host_base_contract` | nothing: both models satisfy that contract, so `wasi.frame` holds under both |
| `X.sound` of `wasm2lean check` on a module whose imports are all WASI, `Wasi.wasi_sound` | the host is `Wasi.host`, in any state, lenient or strict |
| `WasiFull.wasi_sound` | the host is `WasiFull.host`, in any state, with any switches |
| Command proofs in `bench/adopt-cat` | the host is `Wasi.host`, lenient or strict, from the stated initial states |
| `WasiFull.invoke_base` | the module imports none of the 12 further functions, and `rich` is off |

What the contract asks of a host: a call leaves the globals and the size of the memory
alone, and a function that returns nothing through memory changes no byte, whether the call
returns, traps or exits. It says nothing about results, error numbers, files or time.

Assumptions that no theorem removes:

- The model describes the host the program will meet. The evidence is differential testing
  against Node and wasmtime, listed below, not proof.
- `Wasi.State.init` is the state the program starts in: descriptors 0 to 3, the given
  arguments, environment, input and files.

## Where Node and wasmtime disagree

Seen in runs unless marked *source*, which means read in the code of the runtime. The last
column is `WasiFull.host`, and `Wasi.host` where it differs.

| Case | Node 22 | wasmtime 45 | Here |
|---|---|---|---|
| Pointer outside the memory | `EFAULT` | trap | Node's; wasmtime's with `strict` |
| Pointer that is not aligned to its type | accepted | trap | accepted, with `strict` too |
| Clock id or `whence` outside the standard | `EINVAL` | trap | Node's; wasmtime's with `strict` |
| `proc_exit` with a code of 126 or more | exits with it | an error of the runtime | exits with it |
| Several buffers in one `fd_read` or `fd_write` | all of them | the first that is not empty | all of them |
| `fd_readdir` | no `.` and `..` | begins with `.` and `..` | wasmtime's; `Wasi`: Node's |
| `missing/../a` | is `a` | `ENOENT` | wasmtime's; `Wasi`: Node's |
| Path that starts with `/` | `ENOTCAPABLE` | `EPERM` | wasmtime's; `Wasi`: taken as relative, like neither |
| Empty path | `EINVAL` | `ENOENT` | wasmtime's; `Wasi`: the directory itself, like neither |
| `..` above the directory of the descriptor | depends on the call | `EPERM` | wasmtime's; `Wasi`: `ENOTCAPABLE` |
| Path that ends with a slash and names a file or a link | mostly drops the slash | depends on the call | Linux's: `ENOTDIR`, or `EEXIST` when creating |
| `path_remove_directory` of `d/` | removes it | `EINVAL` | Node's |
| `path_rename` of `.` | `EINVAL` or `ENOENT` | `EBUSY` | wasmtime's |
| Rights | enforced, can be given up | reported from the access mode; `fd_fdstat_set_rights` is `ENOTSUP` | wasmtime's |
| Reading or writing a file not opened for it | `ENOTCAPABLE` | `EBADF` | wasmtime's; `Wasi`: allowed, like neither |
| `path_open` with a sync flag (`DSYNC`, `RSYNC`, `SYNC`) | opens | `ENOTSUP` | Node's |
| `fd_allocate` | allocates | `ENOTSUP` | Node's |
| `proc_raise` | sends the signal (*source*) | `ENOTSUP` (*source*) | wasmtime's |
| `sock_*` on something that is not a socket | `ENOTSUP` or `ENOTCAPABLE` | `ENOTSOCK` | wasmtime's |
| `poll_oneoff` on a descriptor that is not open | one event | fails with `EBADF` | one event with the error `EBADF` |
| `poll_oneoff` on a CPU-time clock | not checked | `EINVAL`, except for a single relative timer (*source*) | accepted, like the other clocks |
| `poll_oneoff` on a file | fails with `EPERM` | ready, `nbytes` 1 | ready, `nbytes` is what is left |

One call makes Node 22 hang: `path_filestat_set_times` with a time asked to be both the
argument and now. `uvwasi` returns `EINVAL` without giving its lock back, and the next call on
the same directory waits for ever.

Where neither the standard nor both runtimes decide, `WasiFull` follows what the official test
suite asks for. `Wasi` keeps the rows marked "like neither" because command proofs rest on
that file; see the proposal below.

## Evidence

All of it compares outputs, errors, exit status and the files left behind, on programs that
run under the model, Node and wasmtime. It is testing, not proof. CI repeats the rows marked
*push* on every push.

| What | Command | `WasiFull` | `Wasi` |
|---|---|---|---|
| Traps and exits on live instances, 28 cases, 165 steps (*push*) | `bench/trap_store.py` | all agree | all agree |
| Wrong semantics that this has to notice (*push*) | `bench/trap_mutants.py` | 16 of 16 noticed | (the same run) |
| Three programs on which the runtimes disagree (*push*) | `bench/wasi.py divergent` | lenient as Node, strict as wasmtime | |
| Official WASI suite: agrees with both runtimes (*push*) | `bench/regress.py --steps wasi-suite,wasi-suite-base` | 59 of 72 | 50 of 72 |
| The same suite: meets what the test itself expects (Node 59, wasmtime 71) (*push*) | the same | 71 of 72 | 51 of 72 |
| Random file-system programs, 300 of 40 calls (*push*) | `bench/wasi_fuzz.py` | 0 differences where the runtimes agree | not run |
| The same, 9,000 programs with seeds not used while fixing the model (244,138 calls on which the runtimes agree) | `bench/wasi_fuzz.py --programs 1500 --seed 11` to `16` | 0 differences where the runtimes agree | not run |
| C, Zig and other programs, development set | `bench/wasi.py eval --split dev --no-lift` | 292 of 292 | 292 of 292 |
| Rust programs, development set | the same with `--track rustwasi` | 407 of 408 | 407 of 408 |

On the official suite the two runtimes agree with each other on 59 of the 72 tests, so 59 is
the most that a model can reach in the first of the two rows. The one test whose own
expectation is not met, `sock_shutdown-invalid_fd`, traps in both runtimes as well. The one
Rust case that is missing reaches the time limit of 120 s under both models.

The random programs stop counting at the first call on which Node and wasmtime disagree. From
there on the model is compared with wasmtime alone: in 1,104 of the 9,000 programs it differs
at a path that ends with a slash, where it follows Linux, and nowhere else.

The last two rows ran the programs only. The certificates do not depend on the host.

The official suite was first run on this project when the model had 32 functions (40 of 72);
the model has been improved against it since, so it is no longer an unseen set.

## Open

- Real sockets, several preopened directories, and enforcement of rights beyond reading and
  writing have no model.
- The interface contract that the lifter uses for a module (`wasi.frame`) covers the 34
  functions of `Wasi`. A module that imports one of the 12 others is lifted and certified, but
  its frame contracts treat those calls as "anything". `WasiFull.Contract.hostOK` is the
  lemma that would lift this; `lift.py` does not use it yet.
- `strict` follows wasmtime for pointers out of bounds and values outside an enumeration, not for
  unaligned pointers nor for exit codes of 126 or more.
- The compiled reference definition (`--cps`) copies the memory at every store. The
  direct-style interpreter, proved equal to it, does not.

## Proposed for `Wasi.lean`

Not done here: it changes a trusted definition that the `cat` proof names, and checking that
proof again takes hours. When that proof is next replayed anyway, fold `WasiFull` into
`Wasi`, which removes the second model and the three "like neither" rows.
