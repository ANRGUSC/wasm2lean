(module
  (import "seed" "mem" (memory 1))
  (import "seed" "k" (global $k i32))
  (global $ready (mut i32) (i32.const 0))
  (func $init
    ;; mem[4] = mem[0] * k, computed at instantiation from another instance's data
    (i32.store (i32.const 4) (i32.mul (i32.load8_u (i32.const 0)) (global.get $k)))
    (global.set $ready (i32.const 1)))
  (start $init)
  (func (export "value") (result i32) (i32.add (i32.load (i32.const 4)) (i32.shl (global.get $ready) (i32.const 8)))))
