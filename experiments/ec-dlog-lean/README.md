# Checking the elliptic curve examples

Run the fixed examples from *A machine-checked subexponential algorithm for elliptic curve discrete logarithms* with Python 3.10 or later. Only the standard library is needed.

~~~sh
python3 check_examples.py
python3 check_examples.py | diff -u expected.txt -
~~~

The script checks every row and exits with an error on any discrepancy. The second command optionally compares the complete report on systems with `diff`.

The first six inputs are the examples in `ECSolve/PrimaryExamples.lean`. The last row uses the curve and points from the paper's introduction. The script constructs each tiny field by polynomial reduction, enumerates all points including infinity, and walks the multiples of the base until the first return. The columns give the field size, curve cardinality, base order, least logarithm or `none`, input length in bits, and the encoded logarithm or failure word. The prime-field rows use modulus `Z`. The extension rows use `Z^2 + 2` over the field of five elements and `Z^3 + 2Z + 1` over the field of three elements.

For the field of 47 elements, the script also evaluates the normalized elliptic net by Ward's recurrence and computes all 53 target weights. It checks that the only nonzero weight is 9 at index 17. The half-open prefix therefore changes from 0 to 9 between lengths 17 and 18.

These small exhaustive checks run independently of Lean. They exercise the examples and encoding conventions. The complexity proof is in the Lean sources.
