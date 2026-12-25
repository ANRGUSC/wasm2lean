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
| Interface contract for *any* host, `Wasi.Contract` | `lean/Wasm2Lean/WasiContract.lean` | no, proved |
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
  traps, as in wasmtime. Otherwise it returns `EFAULT` or `EINVAL`, as in Node.
- `rich` (the runners' default): there are symbolic and hard links, file times and access
  modes. Without it the 34 functions are those of `Wasi`, unchanged. This is a theorem:
  `WasiFull.hcall_base` for one call and `WasiFull.invoke_base` for a whole run, whatever its
  outcome. With it, the two models differ on programs that only use the 34 functions, in the
  ways that the column "Changed by `rich`" lists.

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
| `fd_filestat_get`, `path_filestat_get` | partial: times are 0, one link, links unknown | times, number of names, links | device 0; the inode is the number of the file, 0 for directories |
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
| `path_link` | missing | modelled | a hard link to a symbolic link is a copy of it |
| `path_symlink`, `path_readlink` | missing | modelled | an absolute target is refused (`EPERM`) |
| `poll_oneoff` | missing | modelled | nothing blocks: descriptors are ready at once, otherwise the clock moves on to the first time that is due |
| `sock_accept`, `sock_recv`, `sock_send`, `sock_shutdown` | missing | stub: `ENOTSOCK`, or `EBADF` | a socket can only come from the embedder, and this one gives none |

A call of a missing function has the outcome `unsupported`. It is never guessed.

### Paths

- `Wasi` resolves a path by its text: `a/../b` is `b` even when `a` does not exist.
- `WasiFull` walks it: everything on the way has to be a directory or a link to one, `..`
  goes to the parent of where the walk is, and leaving the directory of the descriptor is
  `ENOTCAPABLE`. (`Wasi` only stops at the preopened directory.) A path that starts with `/`, is empty or contains a zero byte is refused.

### Limits of both models

- Files live in memory. Growth beyond 16 MiB per file is `EFBIG`
  (`State.maxFileAllocationBytes`). There are no disk-full or permission errors.
- One program runs at a time; no other process changes the files.
- The snapshot follows symbolic links of the host, so a link in the directory given to
  `--dir` appears as what it points to.
- WASI 0.2 and 0.3 and the Component Model are outside.

## Which theorems depend on what

| Theorem | Assumes about the host |
|---|---|
| Lifted equations `fN.eq`, `invoke_eq`, `Frame.sound`, linking equations | nothing: any host |
| `wasi.frame` (frame contracts of a WASI module) | the host satisfies `Wasi.Contract` |
| `Wasi.host_contract` | nothing: `Wasi.host` satisfies the contract |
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

| Case | Node 22 | wasmtime 45 | Here |
|---|---|---|---|
| Pointer outside the memory | `EFAULT` | trap | Node's; wasmtime's with `strict` |
| Clock id or `whence` outside the standard | `EINVAL` | trap | Node's; wasmtime's with `strict` |
| `proc_exit` with a code of 126 or more | exits with the low 8 bits | an error of the runtime | exits with the code |
| Several buffers in one `fd_read` or `fd_write` | all of them | the first that is not empty | all of them |
| `fd_readdir` | no `.` and `..` | begins with `.` and `..` | wasmtime's (`Wasi`: Node's) |
| Path that starts with `/` | taken as relative | `EPERM` | wasmtime's (`Wasi`: Node's) |
| Rights | enforced, can be given up | reported from the access mode; `fd_fdstat_set_rights` is `ENOTSUP` | wasmtime's |
| `fd_allocate` | allocates | `ENOTSUP` | Node's |
| `proc_raise` | sends the signal | `ENOTSUP` | wasmtime's |
| `sock_*` on something that is not a socket | `ENOTCAPABLE` or `EBADF` | `ENOTSOCK` | wasmtime's |
| `poll_oneoff` on a bad descriptor | an event with the error | the call fails with `EBADF` | Node's |
| Access to a file that was not opened for it | `ENOTCAPABLE` | `EBADF` | wasmtime's |

Where neither the standard nor both runtimes decide, the model follows what the official test
suite asks for. Rows two to four and `fd_allocate`, `proc_raise` and `poll_oneoff` were read
in the source of the runtimes; the others show in the test suites.

## Evidence

@@EVIDENCE@@

`bench/trap_store.py` runs its WASI cases on both models.
