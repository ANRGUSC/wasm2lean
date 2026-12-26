"""Locate the pinned Lean project for editable and packaged installations."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

_BUNDLED = Path(__file__).with_name('_lean')
_CHECKOUT = Path(__file__).resolve().parent.parent / 'lean'
_TARGETS = ('Wasm2Lean', 'w2lrun', 'w2lspec', 'w2lwasi', 'w2llink')


def _sources(root):
    picks = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', '*.lean', 'Wasm2Lean/*.lean', 'Wasm2Lean/Contract/*.lean')
    return sorted({p for pattern in picks for p in root.glob(pattern) if p.is_file()})


def _fingerprint(root):
    key = hashlib.sha256()
    for item in _sources(root):
        name = item.relative_to(root).as_posix().encode('utf-8')
        data = item.read_bytes()
        key.update(len(name).to_bytes(8, 'big') + name + len(data).to_bytes(8, 'big') + data)
    return key.hexdigest()


def project_dir():
    explicit = os.environ.get('WASM2LEAN_LEAN_DIR')
    if explicit:
        return Path(explicit).expanduser().resolve()
    if (_CHECKOUT / 'lean-toolchain').is_file() and not (_BUNDLED / 'lean-toolchain').is_file():
        return _CHECKOUT
    cache = Path(os.environ.get('XDG_CACHE_HOME') or Path.home() / '.cache').expanduser()
    return (cache / 'wasm2lean' / _fingerprint(_BUNDLED)).resolve()


def lean_source_id():
    """Fingerprint a configured project or the wheel's payload before setup."""
    root = project_dir()
    if not (root / 'lean-toolchain').is_file():
        root = _BUNDLED if (_BUNDLED / 'lean-toolchain').is_file() else _CHECKOUT
    return _fingerprint(root)


def require_library():
    """Never create a generated-files directory inside an unprovisioned cache."""
    dest = project_dir()
    if not (dest / '.lake/build/lib/lean/Wasm2Lean.olean').is_file():
        raise SystemExit(f'wasm2lean: Lean library unavailable in {dest}; run `wasm2lean setup`')
    if (_BUNDLED / 'lean-toolchain').is_file() and _fingerprint(dest) != _fingerprint(_BUNDLED):
        raise SystemExit(f'wasm2lean: {dest} does not match this wheel’s Lean sources; '
                         'choose a fresh WASM2LEAN_LEAN_DIR and run `wasm2lean setup`')


def check_setup():
    """Diagnose a completed setup using the same Lean selection as 'check'."""
    from .check import run_lean
    require_library()
    dest = project_dir()
    pin = (dest / 'lean-toolchain').read_text(encoding='utf-8').strip()
    runners = _TARGETS[1:]
    for name in runners:
        exe = dest / '.lake/build/bin' / name
        if not exe.is_file() or not os.access(exe, os.X_OK):
            raise RuntimeError(f'missing executable {exe}, run `wasm2lean setup`')
    result = run_lean(['--version'], str(dest), str(dest / '.lake/build/lib/lean'), timeout=30)
    match = re.search(r'^Lean \(version ([^, )]+)', result['out'], re.M)
    if result['timed_out'] or result['rc'] != 0 or not match:
        raise RuntimeError('unable to read the active Lean version, check PATH and LEAN_BIN')
    if pin != 'leanprover/lean4:v' + match[1]:
        raise RuntimeError(f'expected {pin}, found Lean {match[1]}. Check LEAN_BIN and ELAN_TOOLCHAIN')
    return dict(project=str(dest), project_sha256=_fingerprint(dest), toolchain=pin,
                lean_version=match[1], runners=list(runners))


def setup(*, source_only=False):
    """Prepare the source payload in a writable cache; optionally build through Lake."""
    dest = project_dir()
    if (_BUNDLED / 'lean-toolchain').is_file() and not (dest / 'lean-toolchain').is_file():
        if dest.exists():
            raise RuntimeError(f'{dest} already exists but is not a Lean project; choose a new path')
        dest.parent.mkdir(parents=True, exist_ok=True)
        # Commit the copy atomically, so an interrupted setup cannot leave a partial payload.
        with tempfile.TemporaryDirectory(prefix='.setup-', dir=dest.parent) as tmp:
            stage = Path(tmp) / 'project'
            for item in _sources(_BUNDLED):
                dst = stage / item.relative_to(_BUNDLED)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(item, dst)
            try:
                stage.rename(dest)
            except OSError:
                if not (dest / 'lean-toolchain').is_file() or _fingerprint(dest) != _fingerprint(_BUNDLED):
                    raise
    pin = dest / 'lean-toolchain'
    if not pin.is_file():
        raise RuntimeError(f'no Lean project at {dest}; install the packaged CLI or set WASM2LEAN_LEAN_DIR')
    if (_BUNDLED / 'lean-toolchain').is_file() and _fingerprint(dest) != _fingerprint(_BUNDLED):
        raise RuntimeError(f'{dest} does not match this wheel’s Lean sources; configure a fresh cache directory')
    if not source_only:
        pool = os.environ.get('LEAN_BIN')
        lake = str(Path(pool) / 'lake') if pool else shutil.which('lake')
        if not lake:
            raise RuntimeError('Lake is required; install elan and put lake on PATH, then retry')
        env = dict(os.environ, ELAN_TOOLCHAIN=pin.read_text(encoding='utf-8').strip())
        subprocess.run([lake, 'build', *_TARGETS], cwd=dest, env=env, check=True)
    return dest
