import BlackReduction
import BinaryPT.Solve

namespace BlackDLP

theorem oracle_discrete_logarithm : OracleTheorem :=
  from_public BinaryDLP.polynomial_time

#print axioms oracle_discrete_logarithm

end BlackDLP
