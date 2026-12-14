import BinaryTwo.Mask
import BinaryTwo.Fold
import BinaryTwo.Projection
import BinaryTwo.Window

/-!
# From a table identity to a sparse polynomial decomposition

The single low-degree identity is multiplied by the indicator on all
base-field units.  For polynomial bookkeeping the low trace already
contains a factor X^s. The projection introduces one more such factor,
both invertible at every point where multiplicities are queried.
-/

namespace BinaryTwo.Mask

open Polynomial BinaryHermite
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
  {d s : ℕ} {η c : K} {μ : Finset K}

/-- Polynomial form of the separated low-trace identity. -/
theorem decompose (p : BinaryTwo.Size d s) (M : UnitsAt (s*s) μ)
    (hη : η=0 ∨ η=1) (hc : c^(s*s)=c)
    (P G : K[X]) (hP : P.natDegree ≤ 2*d*s) (hG : G.natDegree ≤ 2*d*s)
    (he : ∀ z ∈ omega (s*s) μ η c, P.eval z = G.eval (z^s)) :
    ∃ A B : K[X], W s (2*d+2) A ∧ W s (2*d+2) B ∧
      X^s * (X^(s+s*s/4+1)*P) = U s η c*A+B := by
  obtain ⟨A,B,ha,hb,hda,hdb,hval⟩ := BinaryTwo.Fold.exists_AB p M c G hG
  let Z := U s η c*A + X^s*B
  have hz (z : K) (h : z∈μ) :
      Z.eval z = ((U s η c).eval z + z^s*(V s s c).eval z) * z * P.eval z := by
    obtain ⟨h₁,h₂⟩ := hval z h
    calc
      _ = ((U s η c).eval z + z^s*(V s s c).eval z) * z * G.eval (z^s) := by
        rw [show Z = U s η c*A + X^s*B from rfl,eval_add,eval_mul,eval_mul,
          eval_pow,eval_X,h₁,h₂]
        ring
      _ = _ := by
        by_cases hm : z ∈ omega (s*s) μ η c
        · rw [he z hm]
        · rw [eval_indicator p M hη hc h,if_neg hm,zero_mul,zero_mul,zero_mul]
  have hdeg := BinaryTwo.Fold.z_degree p η c A B hda hdb
  have hi := Isolation.isolate p M η c Z P hdeg hP hz
  have hw := Window.transfer p hP hi (Dproj d s η c) (Dproj_sub d s η c)
    (Dproj_moves p η c) (Dproj_W p η c ha hb)
  exact Dproj_decompose η c hw

end BinaryTwo.Mask
