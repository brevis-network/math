# Lean formalizations

Each project has its own Lake configuration, pinned dependencies, and verification instructions.

| Project | Scope | Proofs |
| --- | --- | --- |
| [`binary-dlog`](binary-dlog/) | Polynomial time for binary fields, including an explicit single-tape bound | [Statement](binary-dlog/formal/BinaryPT/PublicStatement.lean) · [Theorem](binary-dlog/formal/BinaryPT/Solve.lean) · [Bit specification](binary-dlog/bare/BitDLPStatement.lean) · [Numerical bound](binary-dlog/priced/SingleStatement.lean) |
| [`dlog`](dlog/) | Finite-field discrete logarithms in polynomial space | [Field theorem](dlog/DLog/Polyspace/DiscreteLog.lean#L91) · [Prime fields](dlog/verification/PrimeField.lean#L68) · [Declaration index](dlog/formalization.yaml) · [Verification](dlog/verification/) |

Run Lake commands from the project directory. For `binary-dlog` use [the formal directory](binary-dlog/formal/). For `dlog` start in `lean/dlog/` for the discrete logarithm proofs.

[All results](../CONTENTS.md)
