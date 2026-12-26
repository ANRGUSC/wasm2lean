"""Which proof was checked: one digest for everything the canonical cat kernel job reads.

The kernel job (bench/adopt-cat/check-locale660-hosted.sh) takes over three hours. A commit
that changes only the scripts checking its result, or the documentation, does not change the
proof. `digest(revision)` names the proof: two revisions with the same digest have the same
files, byte for byte and with the same modes, in INPUTS. It is computed from the git trees of
the two commits, never from what a receipt says about itself.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
INPUTS = (
    'lean',                         # the semantics, their library and the toolchain
    'wasm2lean',                    # the lifter and `wasm2lean check`
    'bench/adopt-cat',              # sections, generators, seeds, check scripts, the final theorem
    'bench/nanoda.py',              # export_module writes the export
    'bench/ExportNamespaces.lean',
)
# Not an input: it changes no proof. In the kernel job it starts the exporter (listed above)
# and writes the manifest. The later jobs repeat the checks of that handoff with their own
# copy, but not the export call. So equal digests do not show that this call is the same at
# both revisions: compare the file itself. A release needs one revision for everything.
EXCEPT = ('bench/adopt-cat/final_handoff.py',)


def git(root, *args):
    return subprocess.run(['git', *args], cwd=root, check=True, stdout=subprocess.PIPE).stdout


def digest(revision, root=ROOT):
    """Raises unless `revision` is a full commit id known here and has every input."""
    if not (isinstance(revision, str) and re.fullmatch(r'[0-9a-f]{40}', revision)):
        raise ValueError(f'not a full commit id: {revision!r}')
    # One entry per file: mode, kind, object id and path.
    entries = git(root, 'ls-tree', '-r', '-z', '--full-tree', revision + '^{commit}', '--', *INPUTS)
    kept, seen = sha256(), set()
    for entry in filter(None, entries.split(b'\0')):
        path = entry.split(b'\t', 1)[1].decode()
        seen.update(i for i in INPUTS if path == i or path.startswith(i + '/'))
        if path not in EXCEPT:
            kept.update(entry + b'\0')
    if seen != set(INPUTS):
        raise ValueError(f'{revision} lacks proof inputs: {sorted(set(INPUTS) - seen)}')
    return kept.hexdigest()


def require_clean(root=ROOT):
    """The files in use are those of the checked-out commit."""
    changed = git(root, 'status', '--porcelain', '--untracked-files=no', '--', *INPUTS)
    if changed:
        raise ValueError(f'proof inputs differ from the checked-out commit: {changed.decode()[:500]}')
