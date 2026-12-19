(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "args_sizes_get" (func $args_sizes_get (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (import "fmt" "memory" (memory 1))
  (import "fmt" "hex" (func $hex (param i32 i32) (result i32)))
  ;; the runtime finds the memory of this command under the usual name
  (export "memory" (memory 0))
  (func $print (param $x i32)
    (i32.store (i32.const 64) (i32.const 128))
    (i32.store (i32.const 68) (call $hex (i32.const 128) (local.get $x)))
    (drop (call $fd_write (i32.const 1) (i32.const 64) (i32.const 1) (i32.const 72))))
  (func (export "_start") (local $i i32) (local $x i32)
    (drop (call $args_sizes_get (i32.const 80) (i32.const 84)))
    (local.set $x (i32.const 1))
    ;; one line per argument (the program name included): powers of 0x1003
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (i32.load (i32.const 80))))
      (local.set $x (i32.mul (local.get $x) (i32.const 0x1003)))
      (call $print (local.get $x))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (call $print (i32.load (i32.const 84)))
    (call $proc_exit (i32.load (i32.const 80)))))
