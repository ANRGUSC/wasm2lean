;; memory.grow, then a write whose buffer and result pointer are in the new page
(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1 4)
  (data (i32.const 16) "from the second page\n")
  (func (export "_start") (local $e i32)
    ;; before growing, the second page is out of bounds
    (i32.store (i32.const 0) (i32.const 65536))
    (i32.store (i32.const 4) (i32.const 21))
    (local.set $e (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (if (i32.eqz (local.get $e)) (then (call $proc_exit (i32.const 1))))
    (if (i32.ne (memory.grow (i32.const 1)) (i32.const 1)) (then (call $proc_exit (i32.const 2))))
    (memory.copy (i32.const 65536) (i32.const 16) (i32.const 21))
    (local.set $e (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 70000)))
    (if (local.get $e) (then (call $proc_exit (i32.const 3))))
    ;; growing beyond the limit fails and changes nothing
    (if (i32.ne (memory.grow (i32.const 10)) (i32.const -1)) (then (call $proc_exit (i32.const 4))))
    (call $proc_exit (i32.add (i32.const 40) (memory.size)))))
