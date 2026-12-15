"""Verify this release's files and small examples using only the Python standard library."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from build_paper import ROOT, PAPER

CODE = ROOT / "lean/ec-dlog-lean"
CS = CODE / "certified"
TEST = ROOT / "experiments/ec-dlog-lean"

def require(condition, label):
    if not condition:
        raise ValueError(label)

def manifest(base, record):
    names = set()
    for row in record.read_text().splitlines():
        want, name = row.split("  ", 1)
        require(name not in names and not Path(name).is_absolute(), "Invalid path " + name)
        path = base / name
        require(path.resolve().is_relative_to(base.resolve()) and not path.is_symlink(),
                "Unsafe path " + name)
        require(sha256(path.read_bytes()).hexdigest() == want, "Hash mismatch " + name)
        names.add(name)
    print("Matched", len(names), "files from", record.relative_to(ROOT))
    return names

def main():
    manifest(PAPER, PAPER / "SHA256SUMS.txt")
    names = manifest(CODE, CODE / "verification/sources.sha256")
    require(len(manifest(CODE, CODE / "checks/logs/modules.sha256")) == 506, "Export graph")
    sys.path.insert(0, str(CS))
    import check
    src, selected, _ = check.plan()
    _, all_inputs, _ = check.plan(True)
    require(len(selected) == 508 and len(all_inputs) == 522 and set(src) == set(all_inputs),
            "Unexpected proof graph")
    require(sum(k != "ECSolve" and "." not in k for k in src) == 28, "Auxiliary set")
    for f in src.values():
        require(f.relative_to(CODE).as_posix() in names, f"Unlisted module {f.name}")
    record = (CODE / "verification/build-all.txt").read_text()
    hashes = dict(re.findall(r"(?m)^ *\d+/522 (\S+) ([a-f0-9]{64})$", record))
    require(hashes == {k:check.digest(v) for k,v in all_inputs.items()}, "Build inputs")
    for text, graph, c, t in [(record, all_inputs, 22294, 15653),
        ((CODE / "verification/audit.txt").read_text(), selected, 22000, 15442)]:
        lines = re.findall(r"(?m)^Module audit (\S+) (\d+) constants (\d+) theorem entries$", text)
        require({m for m,_,_ in lines} == set(graph) and len(lines) == len(graph), "Module audit")
        require(sum(int(a) for _,a,_ in lines)==c and sum(int(b) for _,_,b in lines)==t,
                "Declaration counts")
    require("PASS  522 source modules audited" in record, "Incomplete build log")
    require((CODE / "verification/axioms.txt").read_text() in record, "Axiom reports")
    require("Checked 81087 declarations with no errors" in (CODE / "checks/logs/raw.log").read_text(),
            "Missing first kernel report")
    require("accepted 78373 declarations" in (CODE / "checks/logs/raw.log").read_text(),
            "Missing second kernel report")
    require("Checked 81097 declarations with no errors" in (CODE / "checks/logs/linked.log").read_text(),
            "Missing linked proof report")
    out = subprocess.check_output([sys.executable,"-BS",str(TEST/"check_examples.py")],text=True)
    require(out == (TEST/"expected.txt").read_text(), "Example mismatch")
    print(out, end="")
    print("PASS  Stored checks and seven examples. Use check-all for a fresh Lean build.")

if __name__ == "__main__":
    main()
