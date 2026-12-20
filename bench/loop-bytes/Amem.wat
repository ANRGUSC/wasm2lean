(module
  (memory 1)
  (func (export "twice_count") (param $n i32) (result i32)
    (local $a i32)
    (block $done
      (loop $again
        local.get $n i32.eqz br_if $done
        local.get $a i32.const 119 i32.store8
        local.get $a i32.const 2 i32.add local.set $a
        local.get $n i32.const 1 i32.sub local.set $n
        br $again))
    local.get $a))
