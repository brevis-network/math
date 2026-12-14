import SingleStatement
import QuantPT.PriceNumber

theorem SingleDLP.polynomial_time : SingleDLP.PolynomialTime :=
  BinaryDLP.Fixed.bit_bound

#print axioms SingleDLP.polynomial_time
