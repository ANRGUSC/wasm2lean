"""Build and compare clean release artifacts for HEAD. Never publish them."""
import argparse
from email.parser import BytesParser
import gzip
from hashlib import sha256
from importlib.metadata import version
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
INPUTS = ['LICENSE', 'README.md', 'pyproject.toml', 'wasm2lean', 'docs/tutorial/Answer.lean',
          'lean/__init__.py', 'lean/lean-toolchain', 'lean/lakefile.toml', 'lean/lake-manifest.json',
          ':(glob)lean/*.lean', 'lean/Wasm2Lean']
EXTRAS = {'PKG-INFO', 'setup.cfg'} | {'wasm2lean.egg-info/' + name for name in
          ('PKG-INFO', 'SOURCES.txt', 'dependency_links.txt', 'entry_points.txt', 'top_level.txt')}


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_tar(archive):
    files = {}
    for item in archive:
        if item.isdir():
            continue
        path = Path(item.name)
        require(item.isfile() and not path.is_absolute() and '..' not in path.parts
                and path.as_posix() == item.name and item.name not in files,
                f'unexpected archive entry {item.name}')
        files[item.name] = archive.extractfile(item).read()
    return files


def canonical_sdist(path, sources, epoch):
    """Setuptools uses local owners, mtimes and gzip headers. Preserve all file bytes."""
    with tarfile.open(path) as archive:
        payload = read_tar(archive)
    prefix = path.name[:-len('.tar.gz')] + '/'
    require(set(payload) == {prefix + f for f in sources.keys() | EXTRAS},
            'sdist file list differs from the expected source package')
    for name, data in sources.items():
        require(payload[prefix + name] == data, f'sdist changed {name}')
    with path.open('wb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=epoch) as gz:
        with tarfile.open(mode='w', fileobj=gz, format=tarfile.PAX_FORMAT) as archive:
            for name, data in sorted(payload.items()):
                item = tarfile.TarInfo(name)
                item.size, item.mtime = len(data), epoch
                archive.addfile(item, io.BytesIO(data))


def verify_wheel(path, sources):
    expected = {}
    for name, data in sources.items():
        if name.startswith('wasm2lean/'):
            expected[name] = data
        elif name.startswith('lean/'):
            expected['wasm2lean/_' + name] = data
        elif name == 'docs/tutorial/Answer.lean':
            expected['wasm2lean/_example/Answer.lean'] = data
    with ZipFile(path) as wheel:
        names = wheel.namelist()
        require(len(names) == len(set(names)), 'duplicate wheel member')
        metadata, = [n for n in names if n.endswith('.dist-info/METADATA')]
        info = BytesParser().parsebytes(wheel.read(metadata))
        release = info['Version']
        dist = f'wasm2lean-{release}.dist-info/'
        require(info['Name'] == 'wasm2lean' and info['License-Expression'] == 'BSD-3-Clause'
                and info['Requires-Python'] == '>=3.9' and not info.get_all('Requires-Dist')
                and path.name == f'wasm2lean-{release}-py3-none-any.whl', 'unexpected wheel metadata')
        expected[dist + 'licenses/LICENSE'] = sources['LICENSE']
        expected[dist + 'entry_points.txt'] = b'[console_scripts]\nwasm2lean = wasm2lean.__main__:main\n'
        extra = {dist + n for n in ('METADATA', 'WHEEL', 'RECORD', 'top_level.txt')}
        require(set(names) == expected.keys() | extra, 'wheel file list differs from the expected payload')
        for name, data in expected.items():
            require(wheel.read(name) == data, f'wheel changed {name}')
        return release


def stage(dest, sources, *, source_tree=True):
    for name, data in sources.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        if source_tree:
            path.chmod(0o644)  # wheel embeds source permissions


def backend(src, out, epoch, kind):
    out.mkdir(exist_ok=True)
    subprocess.run([sys.executable, '-I', '-c',
                    f'from setuptools.build_meta import build_{kind}; import sys; build_{kind}(sys.argv[1])',
                    str(out)], cwd=src, env=dict(os.environ, SOURCE_DATE_EPOCH=str(epoch)), umask=0o022, check=True)
    artifact, = out.glob('*.tar.gz' if kind == 'sdist' else '*.whl')
    return artifact


def build(out):
    if out.exists():
        raise FileExistsError(f'choose a new output directory, {out} exists')
    revision = git('rev-parse', 'HEAD').decode().strip()
    require(not git('status', '--porcelain', '--untracked-files=no'), 'commit tracked changes before building')
    epoch = int(git('log', '-1', '--format=%ct', revision))
    with tarfile.open(fileobj=io.BytesIO(git('archive', revision, '--', *INPUTS))) as archive:
        sources = read_tar(archive)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for attempt in ('direct', 'roundtrip'):
            dest = tmp / attempt
            src = dest / 'tree'
            stage(src, sources)
            sdist = backend(src, dest, epoch, 'sdist')
            canonical_sdist(sdist, sources, epoch)
            if attempt == 'roundtrip':
                with tarfile.open(sdist) as archive:
                    stage(dest, read_tar(archive))
                src = dest / sdist.name[:-len('.tar.gz')]
            wheel = backend(src, dest, epoch, 'wheel')
            release = verify_wheel(wheel, sources)
        artifacts = {}
        for path in (sdist, wheel):
            data = path.read_bytes()
            require((tmp / 'direct' / path.name).read_bytes() == data, f'unreproducible {path.name}')
            artifacts[path.name] = data
        report = dict(revision=revision, version=release, source_date_epoch=epoch,
                      builder={k: version(k) for k in ('setuptools', 'wheel', 'packaging')},
                      python=sys.version.split()[0], lean=sources['lean/lean-toolchain'].decode().strip(),
                      sha256={name: sha256(data).hexdigest() for name, data in artifacts.items()})
        out.mkdir(parents=True, exist_ok=False)
        stage(out, artifacts, source_tree=False)
        (out / 'build.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
        print((out / 'build.json').read_text())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new artifact directory')
    args = parser.parse_args()
    try:
        build(args.output)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'build failed: {exc}\n')
