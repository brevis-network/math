import AbstractField
import BinaryPT.Solve

namespace PublicAudit
universe u

/-- Apply the public theorem to all finite fields of characteristic two. -/
theorem abstractPolynomialTime : AbstractPolynomialTime.{u} :=
  abstractField BinaryDLP.polynomial_time

#print axioms abstractPolynomialTime
end PublicAudit
