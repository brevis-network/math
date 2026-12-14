# Exact kernel over the Fermat number F₇

The coefficient ring is the integer quotient modulo
$L=2^{128}+1=P Q$, with
$P=59649589127497217$ and $Q=5704689200685129054721$.
The solver uses the two given prime factors only if the elimination splits.
It verifies their product and coprimality at startup.

## Reproduction

The C++17 source uses OpenMP, 128-bit compiler integers and the header-only
Boost.Multiprecision library. Build on the target machine from the project
root. The optional Python checks use the standard library.

```sh
mkdir -p tmp/paired256/panel
exe=tmp/paired256/panel/panel256
g++ -O3 -std=c++17 -march=native -fopenmp tests/panel256.cpp -o "$exe"
"$exe" --selftest
python3 -BS tests/panel256.py selftest "$exe"
"$exe" --bench 1060 1025 6
"$exe" solve 8760 8361 /tmp/bin-pt-d32/transfer /tmp/bin-pt-d32/basis 6
python3 -BS tests/panel256.py verify 8760 8361 /tmp/bin-pt-d32/transfer /tmp/bin-pt-d32/basis
```

For a scalar build omit `-march=native` and specify `-DPANEL256_PORTABLE`.
Both backends implement the same operations. The compile-time choice avoids
any AVX-512 requirement for scalar binaries. The final numeric argument of
each C++ command chooses one to six threads and defaults to six.

The `solve` command takes the row count, column count, input file, output
file and optional thread count. Its input is a dense row-major matrix without
a header. Each coefficient occupies exactly 16 little-endian bytes, low
64-bit word first. Input representatives range from zero through $2^{128}-1$.
The single remaining residue $2^{128}$ is excluded **only** from the input
format. All internal arithmetic and text output support it.

Each output line is one kernel vector, containing all coordinates in order
as decimal integers separated by spaces. An empty file denotes a zero kernel.
Without a split the output is a basis over $\mathbb Z/L$, with an identity
submatrix at the free coordinates. If a split occurs, the program also
writes `.p` and `.q` files appended to the output name, giving separate bases
over the two fields. It combines their vectors by CRT, padding the shorter
list with zero vectors. If the component nullities differ, this combined
list generates the kernel and the module is not free.

## Integer arithmetic

Set $B=2^{43}$ and write each residue as $a+B b+B^2 c$, where
$0\le a,b<B$ and $0\le c<2^{42}$, with one additional triple
$(0,0,2^{42})$ for $-1$. Multiplication uses $B^3=-2\pmod L$.
The scalar backend uses signed 128-bit accumulators for three folded
convolution coefficients. With fewer than $2^{30}$ summands, each has
magnitude at most $5\cdot2^{30} B^2<2^{119}$.

The AVX512IFMA backend forms eight dot products per block. For each
convolution degree $i$ it accumulates the low and high 52-bit halves of
individual products separately, giving $l_i+2^{52}h_i$.
The total number of products in a coefficient is at most $3\cdot128$.
Thus $l_i<384\cdot2^{52}$ and $h_i<384\cdot2^{34}$.
Using $2^{52}=512 B$, subtracting the dot product from $(a,b,c)$ gives

$$
\begin{aligned}
a' &= a-l_0+2l_3+1024h_2,\\
b' &= b-l_1+2l_4-512h_0+1024h_3,\\
c' &= c-l_2-512h_1+1024h_4.
\end{aligned}
$$

All intermediate values fit in signed 64-bit lanes. A carry pass propagates
at bit widths 43, 43 and 42, subtracting the last carry from the low limb
because $2^{128}=-1$. The first vector pass leaves the middle and high
limbs in range and the low limb within $2^{22}$ of its range. A second
pass leaves only the possible exceptions $(-1,0,0)$ and
$(B,B-1,2^{42}-1)$, both representing $-1$. The wider scalar sums take
one additional pass. No floating-point operations enter the ring arithmetic.

## Elimination and checks

Each 128-column panel uses row permutations and unit pivots. The lower
triangle stores multipliers. A triangular solve followed by a Schur update
applies the delayed row operations to all trailing columns. A free column
is skipped when every active entry vanishes. If a column has nonzero
entries but no unit pivot, the solver finishes the pending trailing update
and resumes from that column independently over $P$ and $Q$. Operations
on the unsplit prefix remain valid by reduction. On each branch all later
arithmetic can still be computed modulo $L$ because it maps to the branch
field. Zero tests and inverses use the active field.

The program checks the inverse of each pivot. Back substitution sets one
free coordinate to one and all others to zero. The resulting vectors span
the kernel by triangularity. The solver then rereads the original input
and checks every dot product with arbitrary-precision integers before
writing output. The Python checker independently parses the text and
binary files. Its self-test compares ranks on both prime components for
18 synthetic matrices. Its `verify` command checks residuals and hashes,
while the rank comes from the recorded pivot count.

## Recorded 8,760 by 8,361 example

The matrix had 8,360 unit pivots and free coordinate 8,360 (zero-based).
The kernel was free of rank one over the full ring. The final coordinate
of its generator was one. Both integer residual checks passed. The measured
six-thread run on a Ryzen 7 7800X3D took 28.89 seconds including input,
verification and output, with peak RSS 1,748,608 KiB.

| File | SHA-256 |
| --- | --- |
| Input matrix | `87ba109f834f0d756237d71e48028b0b754be546e9343b957b3e4bd13b99237d` |
| Text basis | `c8a20c8e43705e6ed04a262425c700fca38170fbc12480a5dae48e7987f8010b` |
