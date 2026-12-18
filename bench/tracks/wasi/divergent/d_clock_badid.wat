;; clock_time_get twice and random_get: exit 0 when the calls succeed and time does not go back
(module
  (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
  (import "wasi_snapshot_preview1" "random_get" (func $random (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (data (i32.const 64) "time moves forward\n")
  (func (export "_start") (local $bad i32)
    (local.set $bad (call $clock (i32.const 1) (i64.const 1) (i32.const 0)))
    (local.set $bad (i32.or (local.get $bad) (call $clock (i32.const 1) (i64.const 1) (i32.const 8))))
    (local.set $bad (i32.or (local.get $bad) (call $random (i32.const 16) (i32.const 8))))
    (if (local.get $bad) (then (call $proc_exit (i32.const 2))))
    (if (i64.lt_u (i64.load (i32.const 8)) (i64.load (i32.const 0))) (then (call $proc_exit (i32.const 1))))
    ;; an unknown clock is refused
    (if (i32.eqz (call $clock (i32.const 77) (i64.const 1) (i32.const 0))) (then (call $proc_exit (i32.const 3))))
    (i32.store (i32.const 32) (i32.const 64))
    (i32.store (i32.const 36) (i32.const 19))
    (drop (call $fd_write (i32.const 1) (i32.const 32) (i32.const 1) (i32.const 40)))))
