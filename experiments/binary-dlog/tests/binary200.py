"""A 200-bit finite example with two 512-column transfer calculations.

Run python3 -BS tests/binary200.py from the workspace root.
Use --pair 2 3 to test just one pair in the polynomial basis.
No field logarithms or power tables are read.
"""

if __package__:
    from .binary_transfer32 import Parameters, main
else:
    from binary_transfer32 import Parameters, main


CASE = Parameters(
    bits=200,
    curve_b=9,
    shift=(3, 21),
    cutoff=8192,
    plus=(268501,),
    minus=(61681, 340801, 2787601, 3173389601),
    plus_seeds=(463, 463, 914, 914, 524),
    minus_shift=1508408,
)


if __name__ == "__main__":
    main(CASE, __doc__)
