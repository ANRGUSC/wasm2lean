"""Extract byte-identical core modules from the pinned Vesper checker."""
import hashlib
from pathlib import Path
from urllib.request import urlopen

REV = "cad5caefe38a94a5a48a8a470770640aa81ed891"
URL = f"https://raw.githubusercontent.com/robot-head/vesper/{REV}/tools/receipt-component/vesper-receipt-checker.wasm"
SHA256 = "458c515303fb1f336af7069d77ae75151ed23ee2cba19e4b0734fca61dd12f74"
CORES = [
    (4522, 1240357, "a6adb6b4ddf7f43681bf8744cdf7a23171dae0a12f7667cbf5e83da5f5217034"),
    (1244883, 29852, "2ae373508521821ee600dbd54d22236b467ac3514f5466f7bfbfc2e973fd120e"),
    (1274738, 4799, "9c0158cc90e082494a8f15d219ae18d5b2e687feafc643727976ded6a3605cf1"),
    (1283022, 1271, "ba937a8382a0f1f42550497dd5abf09a45d7714fcdc49ccb7e7dcb83fd5c2672"),
]


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Expected SHA-256 {digest}")
    return data


def extract(root):
    target = root / "checker.wasm"
    if not target.exists():
        with urlopen(URL, timeout=120) as stream:
            target.write_bytes(checked(stream.read(), SHA256))
    data = checked(target.read_bytes(), SHA256)
    for index, (start, length, digest) in enumerate(CORES):
        part = checked(data[start:start + length], digest)
        (root / f"core{index}.wasm").write_bytes(part)
        print(index, len(part), digest)


if __name__ == "__main__":
    extract(Path.cwd())
