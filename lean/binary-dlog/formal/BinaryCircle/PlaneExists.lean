import BinaryCircle.QuarticJets
import BinaryCircle.Four

/-!
# Existence of the degree-four section on the actual projections

Translate the center to a half of the degree-two class. The four
translated points have sum zero and hence admit a quartic section.
The explicit change of basis recovers the bilinear section including
every repeated-point condition. No dimension or existence hypothesis
on the space of sections is required.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K G : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2]
  [DecidableEq K] {A c : k}

theorem four_count_shift [AddCommGroup G] [DecidableEq G] (P Q R S T U : G) :
    (four (P-U) (Q-U) (R-U) (S-U)).count (T-U) = (four P Q R S).count T := by
  simp only [four,Multiset.count_cons,Multiset.count_singleton,sub_left_inj]

theorem four_bound [DecidableEq G] (P Q R S T : G) : (four P Q R S).count T ≤ 4 := by
  apply (Multiset.count_le_card T _).trans
  simp [four]

namespace Segre

theorem nonsingular_parameters (R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R) :
    x L ≠ 0 ∧ (x L)^2 + algebraMap k K c ≠ 0 := by
  have hR : x R ≠ 0 := by
    rw [Ne,x_eq_zero_iff,two_nsmul,add_eq_zero_iff_eq_neg]
    exact hr
  have h0 : R ≠ 0 := fun he => hR (by rw [he]; rfl)
  have ha : x L ≠ 0 := fun hx => h0 (hl.symm.trans ((x_eq_zero_iff L).mp hx))
  have hn : L ≠ 0 := fun he => ha (by rw [he]; rfl)
  refine ⟨ha,fun h => hR ?_⟩
  have hz : x L + algebraMap k K c / x L = 0 := by
    apply mul_right_cancel₀ ha
    rw [add_mul,div_mul_cancel₀ _ ha,zero_mul,← sq,h]
  rw [← hl,double L hn ha,hz]
  simp

theorem translated_row (hc : algebraMap k K c ≠ 0) (M : Mobius K) (H ω R L : Point K A c)
    (hr : R ≠ -R) (hl : 2 • L = R) (T : Point K A c) (B : Raw K) (i : ℕ) :
    hit (pull (adj M) B) ((translated hc M H ω R hr).row T i) =
      (M.a*M.d-M.b*M.c)^2 * segreValue B (T-(ω+H-L)) L i := by
  have hx : T-(ω+H) = (T-(ω+H-L))-L := by abel
  have hy : T-(ω+H-R) = (T-(ω+H-L))+L := by rw [← hl]; abel
  simp only [Covers.row,translated,centered,hx,hy,← pull_row,pull_adjoint,hit_scale,segreValue]

end Segre

open Segre

/-- An explicit quartic representative of the plane divisor. -/
theorem exists_through_zero (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H ω R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R)
    (P Q U V : Point K A c) (hs : P+Q+U+V = 2 • (2 • (ω+H)-R)) :
    ∃ B : Raw K, B.Nonzero ∧
      (translated hc M H ω R hr).Vanishes B (four P Q U V) := by
  let Z := ω+H-L
  have hsum : P-Z+(Q-Z)+(U-Z)+(V-Z) = 0 := by
    calc
      _ = P+Q+U+V - 4 • Z := by abel
      _ = 0 := by rw [hs,← hl]; unfold Z; abel
  obtain ⟨B,hB,hv⟩ := four_exists (P-Z) (Q-Z) (U-Z) (V-Z) hsum
  obtain ⟨ha,hb⟩ := nonsingular_parameters R L hr hl
  obtain ⟨W,hW⟩ := convert_surjective ha hb (ordinate L) B
  have hn : W.Nonzero := convert_ne (by rw [hW]; exact hB)
  refine ⟨pull (adj M) W,pull_adjoint_ne M hn,?_⟩
  intro T n ht
  rw [translated_row hc M H ω R L hr hl]
  have hz : segreValue W (T-Z) L n = 0 := by
    apply (transfer W _ _ ha).1 n (ht.trans_le (four_bound _ _ _ _ _))
    intro i hi
    rw [quarticValue,hW]
    apply hv
    rw [four_count_shift]
    exact hi.trans_lt ht
  exact mul_eq_zero_of_right _ hz

end BinaryCircle.Plane
