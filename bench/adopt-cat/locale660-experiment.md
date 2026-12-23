# Canonical f660 locale-construction trace (experimental)

The normalized guest digest is
`316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`.
The trace proposal covers 1,484 calls and 24,927 lifted continuation
steps, and its 6,866-byte entry footprint is recorded in locale660-seed.json.
The recorded full output memory agrees with the separately observed V8
frame. These observations are not a theorem about the guest.

`CatGrowingTrace` independently proves the soundness of the finite
memory checker, including memory.size and successful memory.grow, with
the initial memory's actual size and declared page limit as explicit
inputs. `CatLocale660Seed` proves the static seed chunks from the exact
decoded image. The dynamic seed and the continuation proof are unfinished.

To generate the candidate from the exact guest:
```sh
python3 bench/adopt-cat/guest_locale660_lean.py WASM NEW_OUTPUT_DIRECTORY
```
An optional `--frames` directory supplies the independent V8 comparison.
The output is an experimental set of Lean sources; **generating it does
not imply that Lean checked it**. Do not use its proposed run_model or
run_stable theorems as release evidence. The canonical replay does not
audit this unfinished generator's outputs.
