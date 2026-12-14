# An explicit bound for one deterministic single-tape machine

For every $N$-bit input, one fixed machine halts in at most

$$
(N+2)^k,\qquad k=2^{2^{1139}}
$$

single-tape steps. This is an unconditional upper bound proved in Lean. It includes malformed inputs and all preprocessing. Its magnitude makes it unsuitable for predicting running times. The much smaller multitape exponents in the paper have separate mathematical analyses.

* [SingleStatement.lean](SingleStatement.lean) states the all-input problem with this number substituted for the existential exponent. It imports only the public specification, which is copied byte for byte from [the original](../formal/BinaryPT/PublicStatement.lean).
* [PriceNumber.lean](kernel/PriceNumber.lean) proves `BinaryDLP.Fixed.bit_bound` and `BinaryDLP.Fixed.degree_bound`. For legal degree-$n$ inputs the three bit lists have lengths $n+1,n,n$, giving the step bound $(3n+3)^k$. The conclusion includes the order, the least nonnegative solution when one exists and a certificate of failure otherwise.
* [SingleSolve.lean](SingleSolve.lean) applies the first theorem to obtain `SingleDLP.polynomial_time : SingleDLP.PolynomialTime`. The type spells out the finite alphabet, finite control, individual transitions, halting and output predicate. The degree specialization uses this same all-input result.
* The generated proof also implies the original existential theorem via `BinaryDLP.Fixed.recovers`. These are separate proofs with the same public input and output convention.

## Rebuild and inspect

Build the pinned [formal project](../formal/README.md) first. Run from the repository root with Python 3.10 or later.

```sh
python3 -BS priced/run.py --jobs 2 --replay --fresh
```

The command prints the path of a new directory outside the checkout. Supply `--work /tmp/new-directory-name` to choose one, or `--generate-only` to inspect the generated sources. Even without replay flags the script builds 151 modules with warnings as errors and runs [Audit.lean](Audit.lean). It leaves the original project unchanged. Run sequentially with `--jobs 1` on memory-constrained systems. Even a single kernel reduction of the trace grade can require over 10 GiB of resident memory.

The `--replay` option asks the pinned distribution's `leanchecker` to replay every generated module against its imports. The `--fresh` option separately replays `QuantPT.PriceNumber` and all its imports from an empty environment. See [the audit](logs/Audit.log), [module coverage](logs/replay.log) and [fresh replay](logs/fresh.log). These use the same kernel as the build.

For the separate text export, use the executable described in [the verification instructions](../checks/README.md), with the generated directory as the second argument. The third argument must be a new directory.

```sh
bash priced/export-proof.sh /path/to/lean4export /path/to/generated /tmp/new-exports
DLP_STATEMENT=SingleDLP bash checks/external.sh /tmp/new-exports compare
```

The comparison checks the prefix, names, statement, safety, axiom list and digests. Run a proof checker separately. With the compressed numerical export present, for example, run

```sh
DLP_STATEMENT=SingleDLP bash checks/external.sh output/singleproof leanchecker
```

The numerical archive contains the clean build, with a 26,989,673-byte prefix and 82,903 declarations in the 725,330,835-byte proof. A [second export](logs/compare.log) differed at three display-name suffixes only. See the [clean](clean-exports.sha256) and [other](exports.sha256) digests. All six checking configurations accepted the archived numerical proof. Their results are recorded for [Nanoda](logs/nanoda.log), [Lean](logs/leanchecker.log), [con-ron, con-leche and the paranoid kernel](logs/additional.log), and [lean4lean](logs/lean4lean.log). Several configurations share implementation components. The largest single run used about 18.2 GiB of resident memory.

## Derivation checked by the kernel

1. [make.py](make.py) generates source files under the module prefix `QuantPT`. It reuses the original tree syntax, operational semantics and mathematical libraries. Selected existential witnesses become dependent pairs. [propositions.txt](propositions.txt) identifies proofs to keep as theorems. The transformations include finite case splits and moving equality transports into proof fields. At each literal program the mirror proves a width budget of 64. It checks equality of the two specification files. The two certificate layers have overlapping declaration names and must be loaded in separate environments.
2. [price.lean](price.lean) and the relabeling proof give `BinaryDLP.Fixed.explicit_time : Priced BinaryPT.Price.K` for a closed expression $K$. Write $H$ for the syntax depth and $A$ for the trace exponent of the program witness. [Compiler.lean](Compiler.lean) checks a bound of $2^{164}$ for each elementary operation with `decide +kernel`. Structural induction bounds the compiler exponent by $D\le 2^{200+4H}$.
3. [PriceRules.lean](kernel/PriceRules.lean) handles depth and numerical exponents separately. A numerical grade $r$ asserts $x\le2^r$. For a product, add the input grades. For a sum, take their maximum plus one. For a maximum, take the maximum. A program grade is a direct depth bound. [PriceSpecial.lean](kernel/PriceSpecial.lean) handles finite choices and the arithmetic cases.
4. [PriceShape.lean](kernel/PriceShape.lean), [PriceMove.lean](kernel/PriceMove.lean) and [PriceEngine.lean](kernel/PriceEngine.lean) generate grade functions and proofs from elaborated terms. Each relevant field gets a separate function of its input grades. For a higher-order argument the theorem quantifies over the supplied grade functions and their correctness proofs. Unused scalar parameters may be removed by checking for free variables. The kernel checks each resulting term. The command in [PriceProof.lean](kernel/PriceProof.lean) produces 556 rules in addition to a hand-written arithmetic rule.
5. For the two closed outputs of `Pricer.Rules.BinaryPT.Raw.computed`, kernel reduction proves that the depth grade is $23911$ and that the trace grade $r$ satisfies $r+200+4\cdot23911+5\le 2^{1139}$. No input word is evaluated. [Bound.lean](Bound.lean) proves

   $$
     K=2\max(2,1+\max(5,4(\max(A,2)+1)D))+3
       \le 2^{r+200+4H+5}.
   $$

   The numerical result follows by monotonicity. The proof keeps grades abstract until the last step and never constructs the full exponent.
6. [Audit.lean](Audit.lean) traverses the statements and the transitive closure of proof types and bodies. It rejects unsafe and partial dependencies, dependencies on the generator and extra axioms. The only project definitions in the numerical statements come from the public specification. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## Comparison with the previous estimates

The earlier uniform allowance for whole records yielded $2^{2^{2^{296999}}}$. The optional `--external` flag retains [export.lean](export.lean) and [check.py](check.py) as a comparison. That interpreter uses a different, coarser grading system. It gives depth 23911 and a bound of $2^{2^{45711}}$ in two evaluation orders. Neither external result is a premise of the new proof. See [the Chinese derivation](../../../preprints/A-deterministic-polynomial-time-algorithm-for-discrete-logarithms-in-binary-fields-December-14-2026/research/explicit_tm.md).
