**One function too large for one file** (commit `4a7532f`). The first attempt at the
out-of-distribution set stopped inside `tree_sitter` (212 KB of wasm): Lean ran out of memory
on `F9.lean`, which holds one function, the lexer (2,088 node functions, 766 segment lemmas,
857 equations; 9.8 MB of Lean). Files are cut by bytes of wasm code per batch of functions, and
one function is never cut. Compiled in pieces: the node functions alone take 12 s and 2.2 GB;
400 segment lemmas 26 s and 2.6 GB; the same 400 lemmas in the file of the node functions 40 s
and 3.4 GB; the whole file grows by about 45 MB a second and passes 6 GB after 90 s (stopped
there; the first attempt reached 10.9 GB). Lean keeps 3 to 5 MB per equation of such a function
until the end of the file. A batch whose Lean text exceeds 3 MB is now written as `F<k>` (node
functions and frame contracts) and `F<k>_<j>` (segment lemmas and equations, at most 2 MB
each, importing the earlier files whose lemmas their proofs name). The lexer: six files, 94 s in
all, 2.6 GB at most. Modules without such a function are written exactly as before (the large
dev and held-out modules, the corpus, the tracks). Negative controls `split-eqs-unmodified`
and `split-eqs-wrong-value` (`c2-C4-split-controls`): the equations of a small module forced
into files of their own are accepted, a constant changed in a segment lemma in such a file is
rejected at that lemma. `tree_sitter` was used to find this, so its number below is not a first
touch (recorded in `HELDOUT_TOUCHES.log`).
