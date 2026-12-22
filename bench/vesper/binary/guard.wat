(module
  (import "vesper" "memory" (memory 1))
  (import "vesper" "vesper:certificate/kernel@0.1.0#check"
    (func $check (param i32 i32 i32 i32 i32 i32) (result i32)))
  ;; The caller serializes the two rows and uses equal-width positive decimal
  ;; bounds. Read the two leading digits before transferring
  ;; ownership of the three buffers. No state after the call is trusted.
  (func (export "guard")
    (param $mp i32) (param $ms i32) (param $rp i32) (param $rs i32)
    (param $pp i32) (param $ps i32)
    (result i32)
    local.get $mp
    i32.load8_u offset=207
    local.get $mp
    local.get $ms
    i32.const 1
    i32.shr_u
    i32.add
    i32.load8_u offset=109
    i32.lt_u
    local.get $mp
    local.get $ms
    local.get $rp
    local.get $rs
    local.get $pp
    local.get $ps
    call $check
    i32.const 1
    i32.eq
    i32.and))
