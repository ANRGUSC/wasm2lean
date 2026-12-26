# Preparing a Wasm2Lean 0.3 distribution

This tree has the version number 0.3.0. It is a release only at the commit that the tag
`v0.3.0` names, and a candidate before. A successful package test establishes that a
clean installation can check its first proof. Production approval also
requires the reviewed end-to-end guest theorem and its independent replay.
None of the commands below creates a tag, uploads a package or edits the version.

## Check the package

Work in a clean Linux checkout with Git, Python 3.12, a C toolchain and
[elan](https://github.com/leanprover/elan) on `PATH`. The first Lean build
downloads the toolchain pinned by [lean-toolchain](../lean/lean-toolchain).
Use a new output directory for every check. Run these commands at the
repository root.

```sh
set -eu
work=$(mktemp -d)
python3.12 -m venv "$work/builder"
. "$work/builder/bin/activate"
python -m pip install -r tools/release-requirements.txt
python -m unittest bench.test_release bench.test_wheel_setup bench.test_setup_check
python -m tools.check_release --package-only "$work/candidate"
```

[The workflow](../.github/workflows/campaign4-release.yml) also installs
the exact wheel on Python 3.9 and exercises source staging and lifting.
It runs the Lean proof on Python 3.12.

| File | Evidence |
| --- | --- |
| `wasm2lean-*.tar.gz` | Source distribution with canonical file ordering, owner, permissions and timestamps. |
| `wasm2lean-*.whl` | Wheel built from the source distribution and compared byte for byte with a direct build. |
| `build.json` | Git revision, package version, build tool versions, Lean pin, commit timestamp and SHA-256 of both artifacts. |
| `checks.json` | Created after the checks succeed. Look for the mode and the exact input, Lean project, claim and theorem source digests. |

The [builder](../tools/build_release.py) reads tracked package inputs from
`git archive HEAD` and runs setuptools twice in fresh directories. It checks
the source distribution and the wheel against those inputs. It rejects
omitted, extra or changed package files. The source distribution uses the
commit timestamp for tar and gzip. The same timestamp sets
`SOURCE_DATE_EPOCH` for the wheel. To repeat just the build, run
`python tools/build_release.py "$work/rebuilt"` and compare the `sha256`
maps in both build reports. Use the same OS, Python, build tools and
compression libraries for a byte comparison across machines.

The [installation check](../tools/check_release.py) installs the wheel
without an index or dependencies in a fresh virtual environment outside
the checkout. It clears project overrides, starts with an empty cache, builds
all four runners, verifies the active Lean version with `setup --check`,
checks the bundled Wasm file and then rechecks
`Answer.returns42` with the tutorial source digest pinned. A failed run may
leave build artifacts. Always require exit status zero and a fresh
`checks.json`. Treat a report as evidence only when its source is trusted.

## Recorded rebuilds

The [distribution evidence](../bench/evidence/campaign4-distribution.json)
records the exact commits tested, the GitHub Actions runs and the
corresponding ZIP archive digests. A separate Linux build compared the
archived wheel, source distribution and `build.json` byte for byte.
Each result covers only the revision in its report. To reproduce one,
check out that commit in a clean tree, use the recorded builder versions
and run the build command above. Compare both SHA-256 values with the
corresponding `hosted.build.sha256` map.

## Production preflight

A package report with `mode = "package-only"` covers the steps above.
To run the production checks, first complete the following review.

1. Review `CatCanonicalCat.io` against the [default no-options
   specification](ADOPTION.md). Require a statement starting from guest
   entry through normal completion, with exact stdout and exit status.
   Check every assumption. In particular, internal allocation, branch and
   cleanup facts must be derived. Runtime observations or a selected
   descriptor loop cannot discharge them.
2. After review, set two pins in [check_release.py](../tools/check_release.py).
   `REVIEWED_CAT_SOURCE` is the SHA-256 of the rendered final theorem and independent type
   assertion. `REVIEWED_DEFINITIONS` has the git blob of each file that defines
   what the statement talks about: the command, the initial state, decoding,
   execution and the WASI model (`DEFINITION_FILES`). Without it, a later edit of `Wasi.lean`
   could change the meaning of a statement whose own digest stays the same. After such an edit
   the gate names the file and stops until it is reviewed again.
   `python3 -m tools.check_release --print-pins` prints both values for the
   checked-out commit. Copy them only for the commit that was reviewed.
   The exact final theorem's namespace and transitive dependencies must be
   accepted by Lean and independently by Nanoda. The ordinary sectional
   receipt deliberately stays false; review `final-receipt.json` and the
   imported definitions and proof dependencies as well.
3. Prepare a clean, reviewed commit with Python package version `0.3.0`.
   Confirm the [core checks](../.github/workflows/ci.yml), the [campaign
   evidence](../bench/CAMPAIGN3.md) and coverage limits for that revision.
   Preserve any failures or conditional results in the release notes.
4. Run everything at that commit on GitHub's runners, in about four and a half
   hours, with one command:

```sh
gh api repos/ANRGUSC/wasm2lean/actions/workflows/campaign3-canonical-cat.yml/dispatches \
  -f ref=BRANCH -f 'inputs[release]=true'
```

   The job `release-ready` stops the run at once if the version or the reviewed
   digest is not set. The last job, `release-preflight`, runs the production
   preflight on the receipt that the same run has made, and keeps the wheel,
   the source distribution and `checks.json` as the artifact `production-preflight`.
   Without `release`, the same workflow replays the proof only. That passed
   [before](../bench/evidence/campaign8-cat-whole-guest.json), with the kernel at
   `b503ff8` and the shards at `e9f106b`, which does not replace the replay of the released commit.

To do the same on one machine, build the [canonical upstream
binary](ADOPTION.md#replay-the-default-guest) and set `module` to its absolute path. Use the
pinned Lean toolchain with `leanexport` and `nanoda_bin` available. In the builder shell run

```sh
(cd lean && lake --version)
export LEAN_BIN="$(cd lean && dirname "$(elan which lean)")"
python -m tools.check_release --cat "$module" "$work/production"
```

This repeats the replay. With `--cat-receipt final-receipt.json` it takes the receipt of a hosted
run instead, and applies the same checks to it. A receipt is a file that anyone can write, and these checks
cannot tell a careful forgery from the real one, nor notice every missing shard: the job that writes the receipt compares the shards
with the export. So use only one that you downloaded from a green run of the workflow above, at this commit. `checks.json` records
which of the two it was (`guest_replayed_here`) and the digest of the receipt.

The chosen new production work directory should be on a disk with substantial
free space: the proof generation and compiled Lean modules are retained,
and the final independent replay temporarily writes the transitive
dependency export there (rather than to a possibly memory-backed
`/tmp`). The export is about 1.6 GB. Nanoda checks it in shards of at most
2.7 GB of memory each, four at a time ([how and why](ADOPTION.md#checking-the-export-in-shards)).
Python needs about 2 GB more to verify them. The replay writes the
receipt only if every declaration of the export was checked in an accepted
shard under the same three standard axioms. Insufficient disk, memory, or time
fails the replay and cannot produce a successful final receipt.

The preflight refuses an unreviewed source, a development version or
different raw Wasm bytes before building. It repeats the package checks and
runs a fresh complete canonical replay, including the final locale certificate
and independent checker, unless it is given the receipt of one. It requires the same
revision for the kernel and the independent checker, the digest of the proof
inputs in that revision's git tree, raw input digest, reviewed proof source digest, named theorem,
positive whole-guest verdict and matching Lean and Nanoda theorem counts.
Success writes `mode = "production-preflight"` and the guest evidence in
`checks.json`. Review the evidence and the theorem statement before any
publication decision.
