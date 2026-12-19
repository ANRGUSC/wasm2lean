(module
  ;; the memory and the function table that the C modules of this program share
  (memory (export "memory") 4)
  (table (export "__indirect_function_table") 64 funcref))
