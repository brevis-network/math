"""Hermite recovery for the q=128, d=6, L=16513 integration example.

Run 'python3 tests/hecke_hermite_decode.py' after creating the input file.
Add '--adaptive' to use degree bisections and simultaneous digit shifts.
Only Python's standard library and a C++17 compiler are required.
"""

import argparse
import json
from pathlib import Path
from platform import machine
import subprocess
import tempfile


def decode(data, verbose=False, adaptive=False):
    """Return raw exponents in [0,2^42-1) in target order."""
    if (data["q"], data["d"], data["m"], data["modulus"]) != (128, 6, 16513, 4399239010919):
        raise ValueError("the integration decoder requires the q=128 Conway model")
    labels = [(int(x) - int(data["label0"])) % 16513 for x in data["labels"]]
    points = list(map(int, data["zs"]))
    targets = list(map(int, data["targets"]))
    if len(labels) != len(points):
        raise ValueError("one label is required for every point")
    rows = [f"{len(points)} {len(targets)} {int(data['alpha'])}"]
    rows.extend(f"{z} {a}" for z, a in zip(points, labels))
    rows.extend(map(str, targets))
    with tempfile.TemporaryDirectory(prefix="hermite-decoder-") as tmp:
        binary = Path(tmp) / "hermite"
        command = ["g++", "-std=c++17", "-O3"]
        if machine().lower() in {"amd64", "x86_64"}:
            command.append("-march=native")
        command.extend([str(Path(__file__).with_suffix(".cpp")), "-o", str(binary)])
        subprocess.run(command, check=True)
        run = [str(binary)] + (["--verbose"] if verbose else [])
        if adaptive:
            run.append("--adaptive")
        result = subprocess.run(run, input="\n".join(rows)+"\n", text=True,
                                stdout=subprocess.PIPE, check=True)
    values = list(map(int, result.stdout.split()))
    if len(values) != len(targets):
        raise ValueError("unexpected number of results")
    return values


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--adaptive", action="store_true")
    parser.add_argument("path", nargs="?", type=Path,
                        default=Path(__file__).with_name("hecke_hermite_input.json"))
    args = parser.parse_args()
    print(decode(json.loads(args.path.read_text()), verbose=True, adaptive=args.adaptive))
