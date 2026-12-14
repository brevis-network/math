"""Independent file-format, rank and residual checks for panel256.cpp."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

P = 59649589127497217
Q = 5704689200685129054721
L = (1 << 128) + 1


def read_basis(path, cols, modulus):
    basis = []
    for line in path.read_text(encoding="ascii").splitlines():
        words = line.split()
        if len(words) != cols or not all(w.isdecimal() for w in words):
            raise ValueError("wrong number or format of coefficients")
        vector = list(map(int, words))
        if not all(0 <= x < modulus for x in vector):
            raise ValueError("noncanonical basis coefficient")
        basis.append(vector)
    return basis


def verify(rows, cols, source, output):
    """Use Python integers on the original little-endian input rows."""
    basis = read_basis(output, cols, L)
    digest = sha256()
    with source.open("rb") as stream:
        for i in range(rows):
            raw = stream.read(16 * cols)
            if len(raw) != 16 * cols:
                raise ValueError("short input matrix")
            digest.update(raw)
            row = [int.from_bytes(raw[j:j+16], "little") for j in range(0, len(raw), 16)]
            for v in basis:
                if sum(a*b for a, b in zip(row, v)) % L:
                    raise ArithmeticError(f"nonzero residual in row {i}")
        if stream.read(1):
            raise ValueError("excess input data")
    return dict(rows=rows, cols=cols, vectors=len(basis), input_sha256=digest.hexdigest(),
                output_sha256=sha256(output.read_bytes()).hexdigest())


def rank(rows, prime):
    """Scalar row elimination, without using any pivots from the C++ solver."""
    pivots = {}
    for raw in rows:
        row = [x % prime for x in raw]
        for j, x in enumerate(row):
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, prime)
                pivots[j] = [a*inv % prime for a in row]
                break
            for k, t in enumerate(pivots[j]):
                row[k] = (row[k]-x*t) % prime
    return len(pivots)


def selftest(executable):
    """Exercise text output, row decoding, independent ranks and CRT generation."""
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert P * Q == L
    rng = Random(82170)
    cases = [[[1, 1]], [[0]], [[P]], [[Q]], [[Q, P], [P, Q]], [[P, 0, 0], [0, Q, P]]]
    edges = [0, 1, P, Q, 2**64 - 1, 2**64, 2**127, 2**128 - 1]
    for m, n in ((2, 11), (17, 8), (9, 9), (14, 18), (22, 17), (134, 137)):
        for split in (False, True):
            matrix = [[rng.randrange(1 << 128) if rng.randrange(3) else rng.choice(edges)
                       for _ in range(n)] for _ in range(m)]
            for row in matrix:
                row[-1] = row[0]
                if split:
                    row[1] = row[1] // P * P
                    row[4] = row[4] // Q * Q
                    row[5] = row[5] // Q * Q
            cases.append(matrix)
    with TemporaryDirectory(dir=executable.parent) as work:
        root = Path(work)
        for i, matrix in enumerate(cases):
            m, n = len(matrix), len(matrix[0])
            source = root / "matrix"
            output = root / f"vectors-{i}"
            source.write_bytes(b"".join(x.to_bytes(16, "little") for row in matrix for x in row))
            result = run([str(executable.resolve()), "solve", str(m), str(n), str(source),
                          str(output), "2"], capture_output=True, text=True)
            if result.returncode:
                raise RuntimeError(result.stderr)
            verify(m, n, source, output)
            basis = read_basis(output, n, L)
            dimensions = [n-rank(matrix, prime) for prime in (P, Q)]
            assert len(basis) == max(dimensions)
            files = [output.with_suffix(s) for s in (".p", ".q")]
            assert files[0].exists() == files[1].exists()
            if dimensions[0] != dimensions[1]:
                assert files[0].exists()
            for prime, path, dimension in zip((P, Q), files, dimensions):
                assert rank(basis, prime) == dimension
                if path.exists():
                    component = read_basis(path, n, prime)
                    assert rank(component, prime) == len(component) == dimension
                    assert all(not sum(a*b for a, b in zip(v, row)) % prime
                               for row in matrix for v in component)
    return dict(independent_rank_cases=len(cases))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="command", required=True)
    modes.add_parser("selftest").add_argument("executable", type=Path)
    operands = modes.add_parser("verify")
    operands.add_argument("rows", type=int)
    operands.add_argument("cols", type=int)
    operands.add_argument("source", type=Path)
    operands.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.command == "selftest":
        print(selftest(args.executable))
    else:
        print(verify(args.rows, args.cols, args.source, args.output))


if __name__ == "__main__":
    main()
