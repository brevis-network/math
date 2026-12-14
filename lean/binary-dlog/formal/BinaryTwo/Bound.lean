import BinaryTwo.Divide
import BinaryTwo.Separation
import BinaryTwo.Local

/-!
# Low-degree value identities imply bounded multiplicity residues

The assumptions concern only base-field units and the binary trace
selector.  The root being tested can be anywhere in the ambient field.
-/

namespace BinaryTwo.Mask

open Polynomial
open BinaryHermite (UnitsAt)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
  {d s : ℕ} {η c : K} {μ : Finset K}

/-- The multiplicity estimate for one nonzero polynomial. The right
side may be zero. -/
theorem order (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η=0 ∨ η=1) (hc : c^(s*s)=c)
    (P G : K[X]) (hn : P ≠ 0)
    (hP : P.natDegree ≤ 2*d*s) (hG : G.natDegree ≤ 2*d*s)
    (he : ∀ z ∈ omega (s*s) μ η c, P.eval z = G.eval (z^s))
    (ξ : K) (hξ : ξ ≠ 0) : rootMultiplicity ξ P % s ≤ 4*d+4 := by
  obtain ⟨A,B,hA,hB,hm⟩ := decompose p M hη hc P G hP hG he
  have hx := mul_ne_zero (pow_ne_zero (s+s*s/4+1) X_ne_zero) hn
  have ht := Local.bound p η c A B _ hA hB hm
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hx) ξ hξ
  rwa [Window.multiplicity hξ hx, Window.multiplicity hξ hn] at ht

/-- Apply the estimate both before and after the s-th power involution. -/
theorem bound (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η=0 ∨ η=1) (hc : c^(s*s)=c) :
    Divide.Bound d s (omega (s*s) μ η c) := by
  intro W G hw hg hdw hdg he
  have hc' : (c^s)^(s*s)=c^s := by rw [pow_right_comm,hc]
  exact ⟨order p M hη hc' W G hw hdw hdg ((swap_values p M hη hc W G).mp he),
    order p M hη hc G W hg hdg hdw (fun z hz => (he z hz).symm)⟩

end BinaryTwo.Mask
