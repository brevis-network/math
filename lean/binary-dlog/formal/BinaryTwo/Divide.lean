import BinaryTwo.Basic
import BinaryHermite.Projection

/-!
# Two further applications of the multiplicity bound

The first application makes both products divisible to order s.
Divide one side by its simple product and the other by its s-th
power. The evaluation identities are unchanged and the first quotient
still contains at least s-1 copies of every factor. The same bound
therefore gives s copies in that quotient. Reversing the roles proves
the extra unit of multiplicity on the other side too.
-/

namespace BinaryTwo.Divide

open Polynomial Finset BinaryHermite

variable {K : Type*} [Field K] {d s : ℕ}

/-- The two-sided form of the trace-set multiplicity lemma. -/
def Bound (d s : ℕ) (Ω : Finset K) : Prop :=
  ∀ W G : K[X], W ≠ 0 → G ≠ 0 →
    W.natDegree ≤ 2*d*s → G.natDegree ≤ 2*d*s →
    (∀ z ∈ Ω, W.eval (z^s) = G.eval z) →
    (∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ W % s ≤ 4*d+4) ∧
    (∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ G % s ≤ 4*d+4)

/-- A multiplicity already greater than the allowed residue reaches
at least the next multiple of s. -/
theorem first_pass (b : Fin d → K) (hb₀ : ∀ i, b i ≠ 0) (hiB : Function.Injective b)
    {P : K[X]} (hp : P ≠ 0) (hv : F b ^ (4*d+5) ∣ P)
    (hm : ∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ P % s ≤ 4*d+4) : F b ^ s ∣ P := by
  rw [F, ← Finset.prod_pow]
  apply Projection.powers_dvd b (fun _ => s) hiB
  intro i
  let ξ := -(b i)⁻¹
  have hξ : ξ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb₀ i))
  have hfac : X - C ξ ∣ factor (b i) := by
    rw [Projection.factor_root (hb₀ i)]
    exact dvd_mul_left _ _
  have hd : X - C ξ ∣ F b :=
    hfac.trans (dvd_prod_of_mem (fun j => factor (b j)) (mem_univ i))
  have hlo : 4*d+5 ≤ rootMultiplicity ξ P :=
    (le_rootMultiplicity_iff hp).mpr ((pow_dvd_pow_of_dvd hd _).trans hv)
  have hs : s ≤ rootMultiplicity ξ P := by
    by_contra! h
    have hb := hm ξ hξ
    rw [Nat.mod_eq_of_lt h] at hb
    omega
  exact (pow_dvd_pow_of_dvd (Projection.factor_dvd_root (hb₀ i)) s).trans
    ((le_rootMultiplicity_iff hp).mp hs)

/-- Cancellation of two possibly different polynomial factors is valid
when their evaluations coincide and are nonzero at the sampled points. -/
theorem Bound.cancel {Ω : Finset K} (hbound : Bound d s Ω) {W G P Q U V : K[X]}
    (hw : W ≠ 0) (hg : G ≠ 0) (hdw : W.natDegree ≤ 2*d*s) (hdg : G.natDegree ≤ 2*d*s)
    (he : ∀ z ∈ Ω, W.eval (z^s) = G.eval z)
    (hu : W = P*U) (hv : G = Q*V)
    (hpq : ∀ z ∈ Ω, P.eval (z^s) = Q.eval z) (hn : ∀ z ∈ Ω, Q.eval z ≠ 0) :
    (∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ U % s ≤ 4*d+4) ∧
    (∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ V % s ≤ 4*d+4) := by
  have hdu : U ∣ W := ⟨P, hu.trans (mul_comm _ _)⟩
  have hdv : V ∣ G := ⟨Q, hv.trans (mul_comm _ _)⟩
  refine hbound U V (ne_zero_of_dvd_ne_zero hw hdu) (ne_zero_of_dvd_ne_zero hg hdv)
    ((natDegree_le_of_dvd hdu hw).trans hdw) ((natDegree_le_of_dvd hdv hg).trans hdg) ?_
  intro z hz
  have hz' := he z hz
  rw [hu, hv, eval_mul, eval_mul, hpq z hz] at hz'
  exact mul_left_cancel₀ (hn z hz) hz'

/-- Factors in the original variable and its Frobenius transform. -/
theorem eval_frobenius [CharP K 2] (sz : BinaryTwo.Size d s) (b : Fin d → K) (z : K) :
    (F (fun i => b i ^ s)).eval (z^s) = (F b).eval z ^ s := by
  obtain ⟨k, hk⟩ := sz.spow
  rw [F, F, eval_prod, eval_prod, ← prod_pow]
  apply prod_congr rfl
  intro i _
  simp only [factor, eval_add, eval_one, eval_mul, eval_C, eval_X, hk, add_pow_char_pow,
    one_pow, mul_pow]

/-- If a polynomial contains s copies of the product, removing just one
still leaves enough copies to use the multiplicity bound again. -/
private theorem split_first (sz : BinaryTwo.Size d s) {P A B : K[X]} (hp : P = A^s * B) :
    P = A * (A^(s-1) * B) ∧ A^(4*d+5) ∣ A^(s-1) * B := by
  have hd := sz.hd
  have hs := sz.hs
  constructor
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), hp]
  · exact dvd_mul_of_dvd_left (pow_dvd_pow A (by omega)) _

private theorem finish_first (b : Fin d → K) (hb₀ : ∀ i, b i ≠ 0)
    (hiB : Function.Injective b) {W U : K[X]} (hw : W ≠ 0)
    (hu : W = F b * U) (hd : F b^(4*d+5) ∣ U)
    (hm : ∀ ξ : K, ξ ≠ 0 → rootMultiplicity ξ U % s ≤ 4*d+4) :
    F b ^ (s+1) ∣ W := by
  have hne : U ≠ 0 := fun hz => hw (by rw [hu, hz, mul_zero])
  rw [hu, pow_succ']
  exact mul_dvd_mul_left _ (first_pass b hb₀ hiB hne hd hm)

/-- The second interpolation has the additional factor required for
both digit minima. The two divisions are performed on different pairs
of quotients of the same original polynomials. -/
theorem upgrade [CharP K 2] (sz : BinaryTwo.Size d s) (b : Fin d → K)
    (hb₀ : ∀ i, b i ≠ 0) (hiB : Function.Injective b) (Ω : Finset K)
    (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hbound : Bound d s Ω) (W G : K[X])
    (hw : W ≠ 0) (hg : G ≠ 0) (hdw : W.natDegree ≤ 2*d*s) (hdg : G.natDegree ≤ 2*d*s)
    (he : ∀ z ∈ Ω, W.eval (z^s) = G.eval z)
    (hvw : F (fun i => b i^s) ^ (4*d+5) ∣ W) (hvg : F b ^ (4*d+5) ∣ G) :
    F (fun i => b i^s) ^ (s+1) ∣ W ∧ F b ^ (s+1) ∣ G := by
  let c : Fin d → K := fun i => b i^s
  have hc₀ (i : Fin d) : c i ≠ 0 := pow_ne_zero _ (hb₀ i)
  have hiC : Function.Injective c := by
    obtain ⟨k, hk⟩ := sz.spow
    intro i j hij
    apply hiB
    apply (iterateFrobenius K 2 k).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← hk]
    exact hij
  obtain ⟨hmw, hmg⟩ := hbound W G hw hg hdw hdg he
  obtain ⟨W₂, hw₂⟩ := first_pass c hc₀ hiC hw hvw hmw
  obtain ⟨G₂, hg₂⟩ := first_pass b hb₀ hiB hg hvg hmg
  obtain ⟨hw₁, hw₁'⟩ := split_first sz hw₂
  obtain ⟨hg₁, hg₁'⟩ := split_first sz hg₂
  constructor
  · apply finish_first c hc₀ hiC hw hw₁ hw₁'
    exact (hbound.cancel hw hg hdw hdg he hw₁ hg₂
      (fun z _ => by rw [eval_pow]; exact eval_frobenius sz b z)
      (fun z hz => by rw [eval_pow]; exact pow_ne_zero _ (hn z hz))).1
  · apply finish_first b hb₀ hiB hg hg₁ hg₁'
    exact (hbound.cancel hw hg hdw hdg he hw₂ hg₁
      (fun z hz => by rw [eval_pow, show (F c).eval (z^s) = _ from eval_frobenius sz b z,
        ← pow_mul, hF z hz]) hn).2

end BinaryTwo.Divide
