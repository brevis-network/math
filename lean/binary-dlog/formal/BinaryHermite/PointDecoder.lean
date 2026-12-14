import BinaryLog.Execute
import BinaryHermite.SquareFamily
import BinaryHermite.Ordered

/-!
# From a common-power decoder to a verified logarithm algorithm

The external table is an arbitrary function on points. Its verification
only uses the public parameters. Soundness for accepted outputs does
not use the derivation or correctness of the table. The completeness
criterion is a single unit relating the point entries to a projection
of the ambient logarithm.
-/

namespace BinaryHermite
open BinaryHecke BinaryKummer BinaryLog
open Family (positions units units_spec points points_iff points_cover)
open Square (remaining)

variable {n a q d r Q h : ℕ} {K : Type*} [Field K] [CharP K 2] [DecidableEq K]

/-- The computation and its precise common-power specification. -/
structure PointDecoder (d q : ℕ) (K : Type*) [Field K] [DecidableEq K] where
  decode : List K → K → (K → K) → ℕ
  correct : ∀ {μ : Finset K} {η c β : K} {zs : List K},
    UnitsAt q μ → (η=0 ∨ η=1) → c^q=c → β^(q^d)=β →
    Function.Injective (Power.orbit q d β) →
    (∀ z, z ∈ zs ↔ z ∈ Mask.omega q μ η c) →
    Normalize.RecoverSpec (Mask.omega q μ η c) β (q^d-1) (decode zs β)

/-- The Hermite implementation, with one elimination per degree test. -/
def decoder (p : Size d r Q h) : PointDecoder d (r*Q) K where
  decode := Ordered.run d r Q
  correct := Ordered.run_correct p

namespace PointDecoder

variable {E I J G : Type*} [AddCommGroup E] [Field I] [DecidableEq I] [Field J]
  {A c : K} {mk : K → K → E}
  (B : PointDecoder d q K) (P : Square n a q d) (D : Elliptic.Data q d E K)

omit [CharP K 2] in
/-- Run-time data. The first embedding labels the base field, and
the second is used to lift selected abscissae to points. -/
def run (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (log : E → ZMod (remaining n q))
    (x y : K) : Option (Option ℕ) :=
  SquareFamily.fromLabels P D A c mk e ι idx labels B.decode log x y

omit [CharP K 2] in
def accepts (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (log : E → ZMod (remaining n q)) : Bool :=
  P.verify (positions q (units e idx) A c) D.alpha (Samples.sample A c mk ι labels)
    log (points e idx A c)

variable (hA : A^q=A) (hc : c^q=c) (e : I →+* K) (ι : J →+* K)
  (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2))

include P in
theorem spec (hA : A^q=A) (hc : c^q=c) (e : I →+* K) (idx : I ≃ Fin q) :
    Normalize.RecoverSpec (positions q (units e idx) A c) D.alpha⁻¹ (q^d-1)
      (B.decode (points e idx A c) D.alpha⁻¹) :=
  B.correct (units_spec e idx) (Samples.eta_bit (Mask.power ⟨_,P.q_power⟩) hA) hc
    (Samples.beta_period D) (Samples.beta_full D) (points_iff e idx A c)

variable [Fintype K] [Field G] [Fintype G]
  (log : E → ZMod (remaining n q)) (hK : Fintype.card K = q^d)
  (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

section
include hA hc hK hG hx hy

/-- Even a false table cannot give an incorrect accepted answer. -/
theorem sound (answer : Option ℕ)
    (ha : B.run P D A c mk e ι idx labels log (f x) (f y) = some answer) :
    Correct x y answer :=
  SquareFamily.fromLabels_correct P D A c mk e ι idx labels B.decode
    (B.spec P D hA hc e idx) log hK hG f x y hx hy answer ha

/-- Complete output characterization, including genuine nonmembership. -/
theorem result_iff (answer : Option ℕ) :
    B.run P D A c mk e ι idx labels log (f x) (f y) = some answer ↔
      accepts P D A c mk e ι idx labels log = true ∧ Correct x y answer := by
  have hu (t : Option ℕ) := Square.run_some P (positions q (units e idx) A c)
    D.alpha (B.decode (points e idx A c) D.alpha⁻¹) (Samples.sample A c mk ι labels)
    log (points e idx A c) (f x) (f y) t
  constructor
  · exact fun ha => ⟨((hu answer).mp ha).1,
      B.sound P D hA hc e ι idx labels log hK hG f x y hx hy answer ha⟩
  · rintro ⟨ha,hr⟩
    have he := (hu _).mpr ⟨ha,rfl⟩
    have hg := B.sound P D hA hc e ι idx labels log hK hG f x y hx hy _ he
    exact (hu answer).mpr ⟨ha,BinaryLog.Correct.unique hg hr⟩

end

section
variable [Fintype J] (model : Anti.Ordinary D A c)
  (hmk : Finish.Represents D A c mk) (W : Projection K (q^d-1) (remaining n q))
  (ht : Finish.Relative D W log)
include hA hc hK model hmk ht

theorem accepted (B : PointDecoder d q K) : accepts P D A c mk e ι idx labels log = true :=
  SquareFamily.verify_relative P D model (units_spec e idx) hK hA hc hmk ι labels _
    (points_cover e idx A c) (B.spec P D hA hc e idx) W log ht

include hG hx hy in
theorem complete :
    ∃ answer, B.run P D A c mk e ι idx labels log (f x) (f y) = some answer ∧
      Correct x y answer :=
  SquareFamily.fromLabels_relative P D model hK hA hc hmk e ι idx labels B.decode
    (B.spec P D hA hc e idx) W log ht hG f x y hx hy

end
end PointDecoder
end BinaryHermite
