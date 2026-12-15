#!/usr/bin/env python3
"""Reconstruct the archived research layout, verifying every byte before use."""
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARCHIVE = ROOT / "dist/ec-dlog/companion"


def safe_path(folder, name):
    """Keep repository data and output under their respective roots."""
    path = folder / name
    if (not name or Path(name).is_absolute() or ".." in Path(name).parts
            or path.resolve() != path.absolute()):
        raise ValueError(f"Invalid archive path {name}")
    return path


def restore():
    index = json.loads((HERE / "record.json").read_text(encoding="utf-8"))
    supplement = safe_path(ROOT, index["supplement"])
    data = {}
    for entry in index["files"]:
        target = safe_path(ARCHIVE, entry["path"])
        if target in data:
            raise ValueError(f"Duplicate path {target}")
        src = entry["source"]
        if src.startswith("supplement/"):
            path = safe_path(supplement, src[len("supplement/"):])
        else:
            path = safe_path(ROOT, src)
        payload = path.read_bytes()
        # Published links follow the split repository layout. The archived
        # manifests refer to the original links, including historical citations.
        for old, new in entry.get("links", {}).items():
            payload = payload.replace(old.encode("utf-8"), new.encode("utf-8"))
        if sha256(payload).hexdigest() != entry["sha256"]:
            raise ValueError(f"Checksum mismatch for {path.relative_to(ROOT)}")
        if target.exists() and target.read_bytes() != payload:
            raise ValueError(f"Unexpected local changes in {target}")
        data[target] = payload
    for path, payload in data.items():
        if not path.exists():
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(payload)
            if path.suffix == ".sh":
                path.chmod(0o755)
    print(f"Verified and assembled {len(data)} files in {ARCHIVE.relative_to(ROOT)}")
    return ARCHIVE


if __name__ == "__main__":
    restore()
