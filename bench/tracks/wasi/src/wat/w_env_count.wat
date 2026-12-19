;; environ_sizes_get and environ_get: exit code = number of variables; the first one is printed
(module
  (import "wasi_snapshot_preview1" "environ_sizes_get" (func $sizes (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "environ_get" (func $get (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (func $strlen (param $p i32) (result i32) (local $n i32)
    (block $end
      (loop $l
        (br_if $end (i32.eqz (i32.load8_u (i32.add (local.get $p) (local.get $n)))))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (br $l)))
    (local.get $n))
  (func (export "_start") (local $count i32) (local $p i32)
    (if (call $sizes (i32.const 0) (i32.const 4)) (then (call $proc_exit (i32.const 200))))
    (local.set $count (i32.load (i32.const 0)))
    (if (i32.gt_u (i32.load (i32.const 4)) (i32.const 30000)) (then (call $proc_exit (i32.const 201))))
    (if (local.get $count)
      (then
        (drop (call $get (i32.const 1024) (i32.const 4096)))
        (local.set $p (i32.load (i32.const 1024)))
        (i32.store (i32.const 8) (local.get $p))
        (i32.store (i32.const 12) (call $strlen (local.get $p)))
        (drop (call $fd_write (i32.const 1) (i32.const 8) (i32.const 1) (i32.const 16)))))
    (call $proc_exit (local.get $count))))
