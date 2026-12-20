(module
  (func (export "twice_count") (param $n i32) (result i32)
    (local $b i32)
    (block $done
      (loop $again
        local.get $n i32.eqz br_if $done
        local.get $b i32.const 1 i32.add local.set $b
        local.get $n i32.const 1 i32.sub local.set $n
        br $again))
    local.get $b local.get $b i32.add))
