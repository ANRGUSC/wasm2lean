(module
  (import "origin" "f" (func $f (param i32) (result i32)))
  (import "origin" "mem" (memory 1))
  (import "origin" "g" (global $g (mut i32)))
  (export "f2" (func $f))
  (export "mem2" (memory 0))
  (export "g2" (global $g))
  (func (export "own") (result i32) (global.set $g (i32.add (global.get $g) (i32.const 1))) (global.get $g)))
