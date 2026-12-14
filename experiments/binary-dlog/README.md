# Reproducing the binary-field calculations

[Paper](../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/paper.pdf) · [Lean specification](../../lean/binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Reference implementation](reference/) · [Test guide](tests/README.md) · [Logs](tests/logs/)

The [reference solver](reference/solve.py) uses integers to encode binary polynomials, with the constant coefficient in the low bit. Start in this directory with Python 3.10 or later. Keep assertions enabled.

```bash
python3 -BS -m reference solve 0x13 2 11
python3 -BS -m reference solve 0x13 8 2
python3 -BS -m reference size 31
python3 -BS tests/check_published.py
```

The first example returns order 15 and exponent 7. The second returns order 5 and a nonmembership witness. The third prints dimensions only. The last command verifies 17 numerical certificates using independent arithmetic. The [example records](reference/checks.json) include all 5,214 nonzero pairs in the selected fields of degrees one through six.

| Task | Command from the repository root |
|---|---|
| Recompute the extended reference examples and compare eleven adaptive checks with their saved outputs | `make RESULT=binary-dlog test` |
| Check the singular-grid example using NumPy and python-flint | `make RESULT=binary-dlog test-singular` |
| Verify the standalone release contains the complete source and recorded results | `make RESULT=binary-dlog check-source` |

For the experimental code, paths such as `reference/` and `tests/` in the individual guides are relative to this directory. In a [standalone release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2) they are relative to `binary-logarithms/`. The [adaptive implementation](reference/adaptive.py) uses explicit columns. The tests for [condensation](tests/check_condense.py) and [the corrected kernel projection](tests/check_projector.py) compare the proposed operations with explicit dense arithmetic at small sizes. The finite tests cannot certify the asymptotic time or space estimates.
