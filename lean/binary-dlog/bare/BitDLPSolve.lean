import BitDLPStatement
import BitDLPBridge
import BinaryPT.Solve

namespace BitDLP

theorem polynomial_time : PolynomialTime :=
  of_polynomial_time BinaryDLP.polynomial_time

end BitDLP

#print axioms BitDLP.polynomial_time
