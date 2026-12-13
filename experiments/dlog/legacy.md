# Earlier discrete logarithm experiments

[Version 2 guide](README.md) · [Original release](https://github.com/kzoacn/math/tree/dlog-v1.1)

[Verification records](verification/README.md) · [BSGS and Pollard rho comparisons](benchmarks/README.md) · [Lean proofs](../../lean/dlog/README.md)

These programs exercise the reductions, numerical bounds and search for the least exponent on small fields. For prime $p$ and $0 < g,h < p$, each solver returns the least $x \ge 0$ such that $g^x \equiv h \pmod p$, or reports that no solution exists. The base may generate a proper subgroup. Primality is an input promise.

**Scope.** The conservative quadrature schedule is already prohibitive for small bit lengths. The paired solver uses the short inner interval branch on all nine timed inputs. A separate experiment evaluates the paired integrals on a finite set and uses them to solve all 144 nonzero input pairs modulo 13. We have no timing for a complete solve with the conservative long interval schedule.

## First run

Start in `experiments/dlog/`. The archived runs used CPython 3.12.12, python-flint 0.9.0 and SymPy 1.14.0. Keep Python assertions enabled. Only the Lean comparisons require a Lean installation.

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -B paired.py 7 2 4 --trace
python3 -B dlog.py 7 2 3 --trace
~~~

Modulo 7 the powers of 2 repeat as $1,2,4$. The paired solver returns `least x: 2` and reports 348 lattice sums. The second query returns `least x: no solution`. For the first target, `python3 -B dlog.py 7 2 4 --trace` traces the alternative prefix search. It counts $2,1,0,0$ solutions on $[0,U)$ for $U=6,3,1,2$, respectively.

## What to run

| Entry | Purpose |
| --- | --- |
| [paired.py](paired.py) | Use signed outer digits and an even number of inner digits. Inspect the long interval parameters with `python3 -B paired.py 11 2 7 --schedule`. |
| [ball.py](ball.py) | Run the signed search with single-axis windows. `--integer` selects fixed-point elementary functions. `--gaussian-short` forces the Gaussian transformation even on short intervals. |
| [linear_shell.py](linear_shell.py) | Test shell interpolation with a sampling precision linear in the squared radius plus one. |
| [dlog.py](dlog.py) | Run a prefix search with discrete Gaussian windows and fixed-point arithmetic. [verify_dlog.py](verify_dlog.py) checks small cases independently with interval arithmetic. |
| [accelerated.py](accelerated.py) | Test the continuous integral variant with rational recurrences on the faces of a cube. |
| [extension.py](extension.py) and [extension_pair.py](extension_pair.py) | Run prefix and signed-ball searches in a polynomial basis using interpolation over auxiliary primes. |
| [extension_root.py](extension_root.py) | Evaluate at one root per auxiliary prime and recover the full integer coefficient vector by lattice reduction and nearest-plane rounding. |
| [extension_block.py](extension_block.py) | Reconstruct a single signed coefficient using short lattice vectors from successive blocks of auxiliary primes. Both the prefix and signed-ball solvers use this routine. |

The field examples specify $Q=p^m$ by a tuple `rule` of length $m$ satisfying $Y^m=\sum_{i=0}^{m-1}\mathrm{rule}[i]Y^i$. The relation must be irreducible modulo $p$. Both the relation and the nonzero input elements use coefficients in increasing degree order, represented by integers from $0$ to $p-1$. Run `python3 -B extension_root.py` for one solvable and one insoluble example over the four-element field.

[ball.py](ball.py) and [paired.py](paired.py) select small radii for the examples. They enumerate the inner points when every axis is short and still interpolate the outer shells using lattice Gaussian sums. In [paired.py](paired.py) the counters `short_boxes` and `paired_boxes` distinguish this branch from paired quadrature. An absent counter has value zero. The default lattice evaluator rounds Arb/Acb enclosures to dyadic rationals and can fall back to fixed-point arithmetic. The Python programs use caches and explicit lists for small examples. The paper analyzes the workspace of the mathematical algorithms separately.

## Reproduce the checks

~~~bash
python3 -B -m unittest discover -v
python3 -B -m unittest discover -s benchmarks -v
python3 -B audit_filter.py
python3 -B test_paired.py --composed
python3 -B audit_plackett.py --lattice-pair
~~~

The first two commands exercise the solver and baseline tests. The remaining commands compare the rank-one Lean example with an independent fixed-point calculation, evaluate a reduced paired quadrature schedule and check an infinite sum with a tail bound. The [verification guide](verification/README.md) explains the error measures and longer runs. The [benchmark guide](benchmarks/README.md) shows how to reproduce the timing tables from the archived records without rerunning the solvers.
