"""Pin exactly the observed locale enumeration in the upstream build helper.

Only the host-side generator is adjusted. The original application sources
and locale contents are unchanged. The resulting Wasm must still match the
frozen raw SHA, including code/data/custom sections.
"""
import argparse
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("build_rs", type=Path)
parser.add_argument("manifest", type=Path)
options = parser.parse_args()
keys = options.manifest.read_text().splitlines()
if not keys or len(keys) != len(set(keys)) or not all(
    re.fullmatch(r"[A-Za-z0-9_-]+/[A-Za-z0-9_-]+\.ftl", key) for key in keys
):
    raise SystemExit("invalid locale order manifest")
text = options.build_rs.read_text()
before = """        for entry in std::fs::read_dir(locale_dir)? {
            let entry = entry?;
            let path = entry.path();"""
after = """        // Wasm2Lean reproduction only: independent of directory order.
        const ORDER: &str = r#"${MANIFEST}"#;
        let mut paths = Vec::new();
        for entry in std::fs::read_dir(locale_dir)? {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "ftl") {
                let key = format!("{component_name}/{}", path.file_name().unwrap().to_string_lossy());
                let rank = ORDER.lines().position(|s| s == key).ok_or_else(|| {
                    std::io::Error::new(std::io::ErrorKind::InvalidData, format!("Unfrozen locale {key}"))
                })?;
                paths.push((rank, path));
            }
        }
        let prefix = format!("{component_name}/");
        if paths.len() != ORDER.lines().filter(|s| s.starts_with(&prefix)).count() {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!("Missing frozen locale in {component_name}")).into());
        }
        paths.sort_unstable_by_key(|(rank, _)| *rank);
        for (_, path) in paths {""".replace("${MANIFEST}", "\n".join(keys))
if text.count(before) != 1:
    raise SystemExit("unexpected upstream locale generator; refusing to patch")
options.build_rs.write_text(text.replace(before, after))
