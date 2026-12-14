"""A 160-bit finite example with two 512-column transfer calculations.

Run python3 -BS tests/binary160.py from the workspace root.
Use --pair 2 3 to test just one pair in the polynomial basis.
No field logarithms or power tables are read.
"""

if __package__:
    from .binary_transfer32 import Parameters, main
else:
    from binary_transfer32 import Parameters, main


CASE = Parameters(
    bits=160,
    curve_b=2,
    shift=(5, 19),
    cutoff=2048,
    plus=(61681, 4278255361),
    minus=(65537, 414721, 44479210368001),
    plus_seeds=(299, 299, 299, 377),
    minus_shift=25197,
)


if __name__ == "__main__":
    main(CASE, __doc__)
