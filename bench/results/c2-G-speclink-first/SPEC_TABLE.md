# Spec test suite: per-file table

Suite: `WebAssembly/spec` at `281d7a72812a`.  Run `c2-G-speclink-first`, interpreter: direct style (`invokeD`, proved equal to `invoke`).
Feature scope claimed by the semantics: `mutable-global, sign-extension, multi-value, bulk-memory-opt`.

Every script ran on the linking semantics (`Wasm2Lean.Link`): its modules are the instances of one program, `spectest` is an ordinary module, every invocation is a call into the program.

**Files that link instances (a `register` command): 34 files, 6720 commands, 712 pass, 6 fail, 6002 skipped.**

Skips in those files: dep 4866, novalidator 220, scope:memory64 206, scope:gc 174, scope:multi-memory 168, scope:function-references 80, scope:extended-const 79, scope:exceptions 68, scope:other 56, text 32, nolink 26, nosem 13, scope:reference-types 10, scope:simd 3, refused 1

**Total: 65529 commands, 27543 pass, 6 fail, 37980 skipped.**

Skips by reason: scope:simd 24481, dep 5196, novalidator 2265, scope:memory64 1996, text 1284, scope:multi-memory 891, scope:gc 778, scope:function-references 445, scope:other 375, scope:exceptions 103, scope:extended-const 85, scope:reference-types 33, nolink 26, nosem 21, refused 1

| File | Commands | Pass | Fail | Skip | Skip reasons |
|---|---|---|---|---|---|
| `address.wast` | 260 | 260 | 0 | 0 |  |
| `align.wast` | 165 | 78 | 0 | 87 | text 46, novalidator 41 |
| `annotations.wast` | 75 | 10 | 0 | 65 | text 65 |
| `binary-leb128.wast` | 91 | 91 | 0 | 0 |  |
| `binary.wast` | 129 | 129 | 0 | 0 |  |
| `block.wast` | 223 | 53 | 0 | 170 | novalidator 155, text 15 |
| `br.wast` | 98 | 77 | 0 | 21 | novalidator 20, text 1 |
| `br_if.wast` | 119 | 90 | 0 | 29 | novalidator 29 |
| `br_on_non_null.wast` | 12 | 1 | 0 | 11 | scope:function-references 11 |
| `br_on_null.wast` | 10 | 1 | 0 | 9 | scope:function-references 9 |
| `br_table.wast` | 188 | 0 | 0 | 188 | scope:function-references 162, novalidator 24, text 2 |
| `bulk-memory/bulk.wast` | 117 | 56 | 0 | 61 | dep 60, nosem 1 |
| `bulk-memory/memory_copy.wast` | 4450 | 4386 | 0 | 64 | novalidator 64 |
| `bulk-memory/memory_fill.wast` | 100 | 36 | 0 | 64 | novalidator 64 |
| `bulk-memory/memory_init.wast` | 250 | 60 | 0 | 190 | dep 122, novalidator 67, nosem 1 |
| `bulk-memory/table-sub.wast` | 3 | 0 | 0 | 3 | novalidator 2, scope:function-references 1 |
| `bulk-memory/table_copy.wast` | 1728 | 114 | 0 | 1614 | dep 1613, nosem 1 |
| `bulk-memory/table_fill.wast` | 45 | 1 | 0 | 44 | dep 25, scope:reference-types 9, novalidator 9, nosem 1 |
| `bulk-memory/table_init.wast` | 792 | 41 | 0 | 751 | dep 681, novalidator 67, scope:gc 2, nosem 1 |
| `call.wast` | 94 | 73 | 0 | 21 | novalidator 19, text 2 |
| `call_indirect.wast` | 173 | 138 | 0 | 35 | novalidator 24, text 11 |
| `call_ref.wast` | 35 | 4 | 0 | 31 | scope:function-references 25, scope:other 6 |
| `comments.wast` | 17 | 12 | 0 | 5 | text 5 |
| `const.wast` | 778 | 702 | 0 | 76 | text 76 |
| `conversions.wast` | 619 | 594 | 0 | 25 | novalidator 25 |
| `custom.wast` | 11 | 11 | 0 | 0 |  |
| `data.wast` | 69 | 40 | 0 | 29 | novalidator 20, scope:extended-const 6, text 1, nosem 1, dep 1 |
| `elem.wast` | 161 | 90 | 0 | 71 | novalidator 20, scope:function-references 16, scope:extended-const 14, dep 9, text 5, nosem 3, scope:reference-types 2, nolink 1, refused 1 |
| `endianness.wast` | 69 | 69 | 0 | 0 |  |
| `exceptions/cast.wast` | 5 | 0 | 0 | 5 | scope:exceptions 5 |
| `exceptions/tag.wast` | 15 | 2 | 0 | 13 | scope:gc 5, scope:exceptions 4, scope:other 4 |
| `exceptions/throw.wast` | 13 | 3 | 0 | 10 | scope:exceptions 10 |
| `exceptions/throw_ref.wast` | 22 | 2 | 0 | 20 | scope:exceptions 20 |
| `exceptions/try_table.wast` | 73 | 9 | 0 | 64 | scope:exceptions 53, scope:function-references 6, scope:other 3, text 2 |
| `exports.wast` | 98 | 66 | 0 | 32 | novalidator 31, text 1 |
| `f32.wast` | 2514 | 2501 | 0 | 13 | novalidator 11, text 2 |
| `f32_bitwise.wast` | 364 | 361 | 0 | 3 | novalidator 3 |
| `f32_cmp.wast` | 2407 | 2401 | 0 | 6 | novalidator 6 |
| `f64.wast` | 2514 | 2501 | 0 | 13 | novalidator 11, text 2 |
| `f64_bitwise.wast` | 364 | 361 | 0 | 3 | novalidator 3 |
| `f64_cmp.wast` | 2407 | 2401 | 0 | 6 | novalidator 6 |
| `fac.wast` | 8 | 8 | 0 | 0 |  |
| `float_exprs.wast` | 927 | 927 | 0 | 0 |  |
| `float_literals.wast` | 179 | 101 | 0 | 78 | text 78 |
| `float_memory.wast` | 90 | 90 | 0 | 0 |  |
| `float_misc.wast` | 471 | 471 | 0 | 0 |  |
| `forward.wast` | 5 | 5 | 0 | 0 |  |
| `func.wast` | 187 | 101 | 0 | 86 | novalidator 51, text 35 |
| `func_ptrs.wast` | 36 | 29 | 0 | 7 | novalidator 7 |
| `gc/array.wast` | 55 | 6 | 0 | 49 | scope:gc 47, scope:other 1, text 1 |
| `gc/array_copy.wast` | 44 | 4 | 0 | 40 | scope:gc 40 |
| `gc/array_fill.wast` | 30 | 3 | 0 | 27 | scope:gc 27 |
| `gc/array_init_data.wast` | 48 | 2 | 0 | 46 | scope:gc 46 |
| `gc/array_init_elem.wast` | 36 | 3 | 0 | 33 | scope:gc 33 |
| `gc/array_new_data.wast` | 30 | 0 | 0 | 30 | scope:gc 30 |
| `gc/array_new_elem.wast` | 24 | 0 | 0 | 24 | scope:gc 24 |
| `gc/binary-gc.wast` | 1 | 1 | 0 | 0 |  |
| `gc/br_on_cast.wast` | 42 | 6 | 0 | 36 | scope:gc 36 |
| `gc/br_on_cast_fail.wast` | 42 | 6 | 0 | 36 | scope:gc 36 |
| `gc/extern.wast` | 23 | 4 | 0 | 19 | scope:gc 18, scope:function-references 1 |
| `gc/i31.wast` | 73 | 2 | 0 | 71 | scope:gc 71 |
| `gc/ref_cast.wast` | 56 | 4 | 0 | 52 | scope:gc 52 |
| `gc/ref_eq.wast` | 89 | 6 | 0 | 83 | scope:gc 83 |
| `gc/ref_test.wast` | 77 | 3 | 0 | 74 | scope:gc 74 |
| `gc/struct.wast` | 31 | 4 | 0 | 27 | scope:gc 24, text 2, scope:other 1 |
| `gc/type-subtyping.wast` | 136 | 42 | 0 | 94 | scope:gc 94 |
| `global.wast` | 124 | 11 | 0 | 113 | scope:extended-const 65, novalidator 39, scope:other 6, text 3 |
| `i32.wast` | 460 | 375 | 0 | 85 | novalidator 83, text 2 |
| `i64.wast` | 416 | 385 | 0 | 31 | novalidator 29, text 2 |
| `id.wast` | 7 | 1 | 0 | 6 | text 6 |
| `if.wast` | 245 | 125 | 0 | 120 | novalidator 92, text 28 |
| `imports.wast` | 221 | 60 | 0 | 161 | dep 121, text 19, scope:exceptions 10, nolink 10, novalidator 1 |
| `inline-module.wast` | 1 | 1 | 0 | 0 |  |
| `instance.wast` | 21 | 0 | 0 | 21 | scope:multi-memory 15, scope:other 6 |
| `int_exprs.wast` | 108 | 108 | 0 | 0 |  |
| `int_literals.wast` | 51 | 31 | 0 | 20 | text 20 |
| `labels.wast` | 29 | 26 | 0 | 3 | novalidator 3 |
| `left-to-right.wast` | 96 | 96 | 0 | 0 |  |
| `linking.wast` | 174 | 43 | 0 | 131 | dep 93, scope:function-references 37, scope:exceptions 1 |
| `load.wast` | 97 | 38 | 0 | 59 | novalidator 46, text 13 |
| `local_get.wast` | 36 | 20 | 0 | 16 | novalidator 16 |
| `local_init.wast` | 10 | 4 | 0 | 6 | scope:function-references 6 |
| `local_set.wast` | 53 | 20 | 0 | 33 | novalidator 33 |
| `local_tee.wast` | 98 | 57 | 0 | 41 | novalidator 41 |
| `loop.wast` | 121 | 79 | 0 | 42 | novalidator 27, text 15 |
| `memory.wast` | 89 | 70 | 0 | 19 | novalidator 16, text 3 |
| `memory64/address64.wast` | 242 | 0 | 0 | 242 | scope:memory64 242 |
| `memory64/align64.wast` | 157 | 37 | 0 | 120 | scope:memory64 74, text 46 |
| `memory64/binary_leb128_64.wast` | 2 | 1 | 0 | 1 | scope:memory64 1 |
| `memory64/bulk64.wast` | 70 | 0 | 0 | 70 | scope:memory64 70 |
| `memory64/call_indirect64.wast` | 2 | 0 | 0 | 2 | scope:memory64 2 |
| `memory64/endianness64.wast` | 69 | 0 | 0 | 69 | scope:memory64 69 |
| `memory64/float_memory64.wast` | 90 | 0 | 0 | 90 | scope:memory64 90 |
| `memory64/load64.wast` | 98 | 47 | 0 | 51 | scope:memory64 38, text 13 |
| `memory64/memory64-imports.wast` | 78 | 8 | 0 | 70 | scope:memory64 66, dep 4 |
| `memory64/memory64.wast` | 68 | 5 | 0 | 63 | scope:memory64 53, novalidator 9, scope:other 1 |
| `memory64/memory_copy64.wast` | 4450 | 3926 | 0 | 524 | scope:memory64 523, novalidator 1 |
| `memory64/memory_copy_mixed.wast` | 43 | 6 | 0 | 37 | scope:multi-memory 37 |
| `memory64/memory_fill64.wast` | 100 | 63 | 0 | 37 | scope:memory64 36, novalidator 1 |
| `memory64/memory_grow64.wast` | 54 | 0 | 0 | 54 | scope:memory64 54 |
| `memory64/memory_init64.wast` | 250 | 65 | 0 | 185 | scope:memory64 183, novalidator 2 |
| `memory64/memory_redundancy64.wast` | 8 | 0 | 0 | 8 | scope:memory64 8 |
| `memory64/memory_trap64.wast` | 172 | 0 | 0 | 172 | scope:memory64 172 |
| `memory64/table64.wast` | 13 | 2 | 0 | 11 | scope:memory64 9, scope:other 2 |
| `memory64/table_copy64.wast` | 1728 | 92 | 0 | 1636 | dep 1591, scope:memory64 44, nosem 1 |
| `memory64/table_copy_mixed.wast` | 4 | 3 | 0 | 1 | scope:memory64 1 |
| `memory64/table_fill64.wast` | 80 | 0 | 0 | 80 | scope:memory64 71, novalidator 9 |
| `memory64/table_get64.wast` | 11 | 0 | 0 | 11 | scope:memory64 11 |
| `memory64/table_grow64.wast` | 27 | 0 | 0 | 27 | scope:memory64 27 |
| `memory64/table_init64.wast` | 888 | 41 | 0 | 847 | dep 681, scope:memory64 96, novalidator 67, scope:gc 2, nosem 1 |
| `memory64/table_set64.wast` | 19 | 0 | 0 | 19 | scope:memory64 19 |
| `memory64/table_size64.wast` | 37 | 0 | 0 | 37 | scope:memory64 37 |
| `memory_grow.wast` | 109 | 93 | 3 | 13 | novalidator 9, dep 3, nolink 1 |
| `memory_redundancy.wast` | 8 | 8 | 0 | 0 |  |
| `memory_size.wast` | 42 | 40 | 0 | 2 | novalidator 2 |
| `memory_trap.wast` | 182 | 182 | 0 | 0 |  |
| `multi-memory/address0.wast` | 92 | 0 | 0 | 92 | scope:multi-memory 92 |
| `multi-memory/address1.wast` | 127 | 0 | 0 | 127 | scope:multi-memory 127 |
| `multi-memory/align0.wast` | 5 | 0 | 0 | 5 | scope:multi-memory 5 |
| `multi-memory/binary0.wast` | 7 | 2 | 0 | 5 | scope:multi-memory 5 |
| `multi-memory/data0.wast` | 7 | 5 | 0 | 2 | scope:multi-memory 2 |
| `multi-memory/data1.wast` | 14 | 1 | 0 | 13 | scope:multi-memory 13 |
| `multi-memory/data_drop0.wast` | 11 | 0 | 0 | 11 | scope:multi-memory 11 |
| `multi-memory/exports0.wast` | 8 | 4 | 0 | 4 | scope:multi-memory 4 |
| `multi-memory/float_exprs0.wast` | 14 | 0 | 0 | 14 | scope:multi-memory 14 |
| `multi-memory/float_exprs1.wast` | 3 | 0 | 0 | 3 | scope:multi-memory 3 |
| `multi-memory/float_memory0.wast` | 30 | 0 | 0 | 30 | scope:multi-memory 30 |
| `multi-memory/imports0.wast` | 8 | 0 | 0 | 8 | nolink 6, scope:multi-memory 2 |
| `multi-memory/imports1.wast` | 5 | 0 | 0 | 5 | scope:multi-memory 5 |
| `multi-memory/imports2.wast` | 20 | 1 | 0 | 19 | dep 10, scope:multi-memory 9 |
| `multi-memory/imports3.wast` | 10 | 0 | 0 | 10 | scope:multi-memory 10 |
| `multi-memory/imports4.wast` | 16 | 0 | 0 | 16 | scope:multi-memory 16 |
| `multi-memory/linking0.wast` | 6 | 3 | 0 | 3 | scope:multi-memory 2, dep 1 |
| `multi-memory/linking1.wast` | 14 | 0 | 0 | 14 | scope:multi-memory 9, dep 3, nolink 2 |
| `multi-memory/linking2.wast` | 11 | 0 | 0 | 11 | dep 8, scope:multi-memory 2, nolink 1 |
| `multi-memory/linking3.wast` | 14 | 1 | 0 | 13 | scope:multi-memory 6, dep 5, nolink 2 |
| `multi-memory/load0.wast` | 3 | 0 | 0 | 3 | scope:multi-memory 3 |
| `multi-memory/load1.wast` | 18 | 2 | 0 | 16 | scope:multi-memory 11, dep 5 |
| `multi-memory/load2.wast` | 38 | 0 | 0 | 38 | scope:multi-memory 38 |
| `multi-memory/memory-multi.wast` | 6 | 0 | 0 | 6 | scope:multi-memory 6 |
| `multi-memory/memory_copy0.wast` | 29 | 0 | 0 | 29 | scope:multi-memory 29 |
| `multi-memory/memory_copy1.wast` | 14 | 0 | 0 | 14 | scope:multi-memory 14 |
| `multi-memory/memory_fill0.wast` | 16 | 0 | 0 | 16 | scope:multi-memory 16 |
| `multi-memory/memory_grow.wast` | 51 | 0 | 0 | 51 | scope:multi-memory 51 |
| `multi-memory/memory_init0.wast` | 13 | 0 | 0 | 13 | scope:multi-memory 13 |
| `multi-memory/memory_size0.wast` | 8 | 0 | 0 | 8 | scope:multi-memory 8 |
| `multi-memory/memory_size1.wast` | 15 | 0 | 0 | 15 | scope:multi-memory 15 |
| `multi-memory/memory_size2.wast` | 21 | 0 | 0 | 21 | scope:multi-memory 21 |
| `multi-memory/memory_size3.wast` | 2 | 2 | 0 | 0 |  |
| `multi-memory/memory_size_import.wast` | 7 | 0 | 0 | 7 | scope:multi-memory 7 |
| `multi-memory/memory_trap0.wast` | 14 | 0 | 0 | 14 | scope:multi-memory 14 |
| `multi-memory/memory_trap1.wast` | 168 | 0 | 0 | 168 | scope:multi-memory 168 |
| `multi-memory/start0.wast` | 9 | 0 | 0 | 9 | scope:multi-memory 9 |
| `multi-memory/store0.wast` | 5 | 0 | 0 | 5 | scope:multi-memory 5 |
| `multi-memory/store1.wast` | 13 | 8 | 0 | 5 | scope:multi-memory 5 |
| `multi-memory/store2.wast` | 25 | 2 | 0 | 23 | scope:multi-memory 23 |
| `multi-memory/traps0.wast` | 15 | 0 | 0 | 15 | scope:multi-memory 15 |
| `names.wast` | 490 | 490 | 0 | 0 |  |
| `nop.wast` | 88 | 84 | 0 | 4 | novalidator 4 |
| `obsolete-keywords.wast` | 11 | 0 | 0 | 11 | text 11 |
| `ref.wast` | 13 | 12 | 0 | 1 | scope:function-references 1 |
| `ref_as_non_null.wast` | 7 | 1 | 0 | 6 | scope:function-references 6 |
| `ref_func.wast` | 18 | 2 | 0 | 16 | dep 10, novalidator 4, nolink 2 |
| `ref_is_null.wast` | 22 | 0 | 0 | 22 | scope:function-references 20, novalidator 2 |
| `ref_null.wast` | 34 | 0 | 0 | 34 | scope:gc 34 |
| `relaxed-simd/i16x8_relaxed_q15mulr_s.wast` | 3 | 0 | 0 | 3 | scope:simd 3 |
| `relaxed-simd/i32x4_relaxed_trunc.wast` | 1 | 0 | 0 | 1 | scope:simd 1 |
| `relaxed-simd/i8x16_relaxed_swizzle.wast` | 6 | 0 | 0 | 6 | scope:simd 6 |
| `relaxed-simd/relaxed_dot_product.wast` | 12 | 0 | 0 | 12 | scope:simd 12 |
| `relaxed-simd/relaxed_laneselect.wast` | 12 | 0 | 0 | 12 | scope:simd 12 |
| `relaxed-simd/relaxed_madd_nmadd.wast` | 20 | 0 | 0 | 20 | scope:simd 20 |
| `relaxed-simd/relaxed_min_max.wast` | 25 | 0 | 0 | 25 | scope:simd 25 |
| `return.wast` | 84 | 64 | 0 | 20 | novalidator 20 |
| `return_call.wast` | 53 | 1 | 0 | 52 | scope:function-references 37, novalidator 13, scope:other 2 |
| `return_call_indirect.wast` | 84 | 2 | 0 | 82 | scope:function-references 51, novalidator 18, text 11, scope:other 2 |
| `return_call_ref.wast` | 53 | 13 | 0 | 40 | scope:function-references 34, scope:other 6 |
| `select.wast` | 157 | 52 | 0 | 105 | dep 71, novalidator 29, scope:reference-types 4, nosem 1 |
| `simd/simd_address.wast` | 49 | 2 | 0 | 47 | scope:simd 41, scope:other 4, text 2 |
| `simd/simd_align.wast` | 100 | 0 | 0 | 100 | scope:other 44, text 34, novalidator 12, scope:simd 10 |
| `simd/simd_bit_shift.wast` | 252 | 0 | 0 | 252 | scope:simd 188, scope:other 25, novalidator 24, text 15 |
| `simd/simd_bitwise.wast` | 169 | 0 | 0 | 169 | scope:simd 127, novalidator 28, scope:other 14 |
| `simd/simd_boolean.wast` | 277 | 0 | 0 | 277 | scope:simd 261, novalidator 12, text 4 |
| `simd/simd_const.wast` | 758 | 121 | 0 | 637 | scope:simd 344, text 181, scope:other 112 |
| `simd/simd_conversions.wast` | 282 | 0 | 0 | 282 | scope:simd 234, text 30, novalidator 18 |
| `simd/simd_f32x4.wast` | 790 | 0 | 0 | 790 | scope:simd 774, text 8, novalidator 8 |
| `simd/simd_f32x4_arith.wast` | 1822 | 0 | 0 | 1822 | scope:simd 1806, novalidator 16 |
| `simd/simd_f32x4_cmp.wast` | 2607 | 0 | 0 | 2607 | scope:simd 2569, novalidator 18, scope:other 14, text 6 |
| `simd/simd_f32x4_pmin_pmax.wast` | 3887 | 0 | 0 | 3887 | scope:simd 3873, text 8, novalidator 6 |
| `simd/simd_f32x4_rounding.wast` | 201 | 0 | 0 | 201 | scope:simd 177, text 16, novalidator 8 |
| `simd/simd_f64x2.wast` | 803 | 0 | 0 | 803 | scope:simd 795, novalidator 8 |
| `simd/simd_f64x2_arith.wast` | 1825 | 0 | 0 | 1825 | scope:simd 1809, novalidator 16 |
| `simd/simd_f64x2_cmp.wast` | 2685 | 0 | 0 | 2685 | scope:simd 2647, novalidator 18, scope:other 14, text 6 |
| `simd/simd_f64x2_pmin_pmax.wast` | 3887 | 0 | 0 | 3887 | scope:simd 3873, text 8, novalidator 6 |
| `simd/simd_f64x2_rounding.wast` | 201 | 0 | 0 | 201 | scope:simd 177, text 16, novalidator 8 |
| `simd/simd_i16x8_arith.wast` | 194 | 0 | 0 | 194 | scope:simd 183, novalidator 11 |
| `simd/simd_i16x8_arith2.wast` | 172 | 0 | 0 | 172 | scope:simd 153, novalidator 17, text 2 |
| `simd/simd_i16x8_cmp.wast` | 465 | 0 | 0 | 465 | scope:simd 421, novalidator 30, scope:other 14 |
| `simd/simd_i16x8_extadd_pairwise_i8x16.wast` | 21 | 0 | 0 | 21 | scope:simd 17, novalidator 4 |
| `simd/simd_i16x8_extmul_i8x16.wast` | 117 | 0 | 0 | 117 | scope:simd 105, novalidator 12 |
| `simd/simd_i16x8_q15mulr_sat_s.wast` | 30 | 0 | 0 | 30 | scope:simd 27, novalidator 3 |
| `simd/simd_i16x8_sat_arith.wast` | 222 | 0 | 0 | 222 | scope:simd 206, novalidator 12, text 4 |
| `simd/simd_i32x4_arith.wast` | 194 | 0 | 0 | 194 | scope:simd 183, novalidator 11 |
| `simd/simd_i32x4_arith2.wast` | 149 | 0 | 0 | 149 | scope:simd 123, novalidator 14, text 12 |
| `simd/simd_i32x4_cmp.wast` | 475 | 0 | 0 | 475 | scope:simd 421, novalidator 30, scope:other 14, text 10 |
| `simd/simd_i32x4_dot_i16x8.wast` | 32 | 0 | 0 | 32 | scope:simd 29, novalidator 3 |
| `simd/simd_i32x4_extadd_pairwise_i16x8.wast` | 21 | 0 | 0 | 21 | scope:simd 17, novalidator 4 |
| `simd/simd_i32x4_extmul_i16x8.wast` | 117 | 0 | 0 | 117 | scope:simd 105, novalidator 12 |
| `simd/simd_i32x4_trunc_sat_f32x4.wast` | 107 | 0 | 0 | 107 | scope:simd 103, novalidator 4 |
| `simd/simd_i32x4_trunc_sat_f64x2.wast` | 107 | 0 | 0 | 107 | scope:simd 103, novalidator 4 |
| `simd/simd_i64x2_arith.wast` | 200 | 0 | 0 | 200 | scope:simd 189, novalidator 11 |
| `simd/simd_i64x2_arith2.wast` | 25 | 0 | 0 | 25 | scope:simd 23, novalidator 2 |
| `simd/simd_i64x2_cmp.wast` | 113 | 0 | 0 | 113 | scope:simd 103, novalidator 10 |
| `simd/simd_i64x2_extmul_i32x4.wast` | 117 | 0 | 0 | 117 | scope:simd 105, novalidator 12 |
| `simd/simd_i8x16_arith.wast` | 131 | 0 | 0 | 131 | scope:simd 123, novalidator 8 |
| `simd/simd_i8x16_arith2.wast` | 211 | 0 | 0 | 211 | scope:simd 186, novalidator 19, text 6 |
| `simd/simd_i8x16_cmp.wast` | 445 | 0 | 0 | 445 | scope:simd 401, novalidator 30, scope:other 14 |
| `simd/simd_i8x16_sat_arith.wast` | 214 | 0 | 0 | 214 | scope:simd 190, text 12, novalidator 12 |
| `simd/simd_int_to_int_extend.wast` | 253 | 0 | 0 | 253 | scope:simd 229, novalidator 24 |
| `simd/simd_lane.wast` | 475 | 0 | 0 | 475 | scope:simd 281, text 106, novalidator 83, scope:other 5 |
| `simd/simd_linking.wast` | 3 | 0 | 0 | 3 | scope:simd 3 |
| `simd/simd_load.wast` | 39 | 0 | 0 | 39 | scope:simd 29, novalidator 5, text 3, scope:other 2 |
| `simd/simd_load16_lane.wast` | 36 | 0 | 0 | 36 | scope:simd 33, novalidator 3 |
| `simd/simd_load32_lane.wast` | 24 | 0 | 0 | 24 | scope:simd 21, novalidator 3 |
| `simd/simd_load64_lane.wast` | 16 | 0 | 0 | 16 | scope:simd 13, novalidator 3 |
| `simd/simd_load8_lane.wast` | 52 | 0 | 0 | 52 | scope:simd 49, novalidator 3 |
| `simd/simd_load_extend.wast` | 104 | 0 | 0 | 104 | scope:simd 86, novalidator 12, text 6 |
| `simd/simd_load_splat.wast` | 126 | 0 | 0 | 126 | scope:simd 114, novalidator 8, text 4 |
| `simd/simd_load_zero.wast` | 39 | 0 | 0 | 39 | scope:simd 29, text 6, novalidator 4 |
| `simd/simd_memory-multi.wast` | 1 | 0 | 0 | 1 | scope:multi-memory 1 |
| `simd/simd_select.wast` | 7 | 0 | 0 | 7 | scope:simd 7 |
| `simd/simd_splat.wast` | 185 | 0 | 0 | 185 | scope:simd 162, novalidator 22, text 1 |
| `simd/simd_store.wast` | 28 | 0 | 0 | 28 | scope:other 10, scope:simd 9, novalidator 6, text 3 |
| `simd/simd_store16_lane.wast` | 38 | 0 | 0 | 38 | scope:simd 33, novalidator 3, text 2 |
| `simd/simd_store32_lane.wast` | 26 | 0 | 0 | 26 | scope:simd 21, novalidator 3, text 2 |
| `simd/simd_store64_lane.wast` | 18 | 0 | 0 | 18 | scope:simd 13, novalidator 3, text 2 |
| `simd/simd_store8_lane.wast` | 54 | 0 | 0 | 54 | scope:simd 49, novalidator 3, text 2 |
| `skip-stack-guard-page.wast` | 11 | 11 | 0 | 0 |  |
| `stack.wast` | 7 | 7 | 0 | 0 |  |
| `start.wast` | 20 | 16 | 0 | 4 | novalidator 3, text 1 |
| `store.wast` | 68 | 10 | 0 | 58 | novalidator 51, text 7 |
| `switch.wast` | 28 | 27 | 0 | 1 | novalidator 1 |
| `table.wast` | 45 | 24 | 0 | 21 | scope:function-references 9, novalidator 6, scope:other 3, text 3 |
| `table_get.wast` | 16 | 1 | 0 | 15 | dep 8, novalidator 5, scope:reference-types 1, nosem 1 |
| `table_grow.wast` | 61 | 8 | 3 | 50 | dep 28, scope:reference-types 8, novalidator 7, nosem 6, nolink 1 |
| `table_set.wast` | 26 | 1 | 0 | 25 | scope:reference-types 9, dep 8, novalidator 7, nosem 1 |
| `table_size.wast` | 39 | 1 | 0 | 38 | dep 35, novalidator 2, nosem 1 |
| `token.wast` | 62 | 35 | 0 | 27 | text 27 |
| `traps.wast` | 36 | 36 | 0 | 0 |  |
| `type-canon.wast` | 2 | 0 | 0 | 2 | scope:other 2 |
| `type-equivalence.wast` | 32 | 3 | 0 | 29 | scope:other 18, scope:function-references 11 |
| `type-rec.wast` | 27 | 10 | 0 | 17 | scope:other 16, scope:function-references 1 |
| `type.wast` | 3 | 1 | 0 | 2 | text 2 |
| `unreachable.wast` | 64 | 64 | 0 | 0 |  |
| `unreached-invalid.wast` | 126 | 7 | 0 | 119 | novalidator 119 |
| `unreached-valid.wast` | 14 | 3 | 0 | 11 | scope:other 10, scope:function-references 1 |
| `unwind.wast` | 50 | 50 | 0 | 0 |  |
| `utf8-custom-section-id.wast` | 176 | 176 | 0 | 0 |  |
| `utf8-import-field.wast` | 176 | 176 | 0 | 0 |  |
| `utf8-import-module.wast` | 176 | 176 | 0 | 0 |  |
| `utf8-invalid-encoding.wast` | 186 | 3 | 0 | 183 | text 183 |
