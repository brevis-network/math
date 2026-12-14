import BinaryCircle.PlaneExists
import BinaryCircle.FourBound
import BinaryCircle.JetLocal
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Exact section orders away from an isolated quadruple point

The two-sided triangular change of the four jet coefficients transports
the degree bound from the quartic coordinates. This excludes any extra
zero and gives exact multiplicities up to and including triple points.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2]
  [DecidableEq K] {A c : k}

namespace Segre

omit [DecidableEq K] in
private theorem convert_nonzero {a D c : K} (ha : a ≠ 0) (hn : a^2+c ≠ 0)
    {B : Raw K} (hB : B.Nonzero) : (convert a D c B).Nonzero := by
  by_contra h
  simp only [Raw.Nonzero,convert,ne_eq,not_or,not_not] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ht := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left ha)
  have hu : B.u = 0 := by
    rw [ht] at h₃
    apply (mul_eq_zero.mp (show a*B.u=0 by grind)).resolve_left ha
  have hf : B.f = a^2*B.e := by rw [h₂,add_zero] at h₁; exact (CharTwo.add_eq_zero.mp h₁).symm
  have he : B.e = 0 := by
    have h0 := mul_eq_zero.mp (show (a^2+c)^2 * B.e = 0 by rw [CharTwo.add_sq]; grind)
    exact h0.resolve_left (pow_ne_zero _ hn)
  simp [Raw.Nonzero,ht,hu,he,hf] at hB

omit [DecidableEq K] [CharP K 2] in
private theorem pull_nonzero (M : Mobius K) {B : Raw K} (hB : B.Nonzero) :
    (pull M B).Nonzero := by
  have h := pull_adjoint_ne (adj M) hB
  have he : adj (adj M) = M := by cases M; simp [adj]
  rwa [he] at h

theorem exact_hit (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R)
    (P Q U V : Point K A c) (B : Raw K) (hB : B.Nonzero)
    (hv : (translated hc M H 0 R hr).Vanishes B (four P Q U V))
    (T : Point K A c) (ht : (four P Q U V).count T < 4) :
    hit B ((translated hc M H 0 R hr).row T ((four P Q U V).count T)) ≠ 0 := by
  let Z := H-L
  let W := pull M B
  let D := translated hc M H 0 R hr
  obtain ⟨ha,hb⟩ := nonsingular_parameters R L hr hl
  have hw : (convert (x L) (ordinate L) (algebraMap k K c) W).Nonzero :=
    convert_nonzero ha hb (pull_nonzero M hB)
  have hrow (S : Point K A c) (n : ℕ) :
      segreValue W (S-Z) L n = hit B (D.row S n) := by
    have hx : S-(0+H) = (S-Z)-L := by unfold Z; abel
    have hy : S-(0+H-R) = (S-Z)+L := by rw [← hl]; unfold Z; abel
    simp only [D,Covers.row,translated,centered,hx,hy,← pull_row,segreValue,W]
  have van (S : Point K A c) (n : ℕ)
      (h : n < (four (P-Z) (Q-Z) (U-Z) (V-Z)).count S) :
      quarticValue W S L n = 0 := by
    generalize he : S+Z = S'
    have he' : S = S'-Z := by rw [← he,add_sub_cancel_right]
    subst S
    rw [four_count_shift] at h
    apply (transfer W _ _ ha).2 n (h.trans_le (four_bound _ _ _ _ _))
    intro j hj
    rw [hrow]
    exact hv S' j (hj.trans_lt h)
  have hd : (four (P-Z) (Q-Z) (U-Z) (V-Z)).card = 4 := by simp [four]
  have hn := quartic_exact hc hw hd van (T-Z) (by rwa [four_count_shift])
  rw [four_count_shift] at hn
  intro hno
  apply hn
  apply (transfer W _ _ ha).2 _ ht
  intro j hj
  rw [hrow]
  rcases hj.eq_or_lt with he|hj
  · rw [he]
    exact hno
  exact hv T j hj

end Segre

namespace Local

open PowerSeries

noncomputable def cut (M : Mobius K) (H R : Point K A c) (B : Raw K) (T : Point K A c) :=
  Covers.section B (project M (horizontal (T-H))) (project M (horizontal (T+R-H)))

theorem cut_coeff (hc : algebraMap k K c ≠ 0) (M : Mobius K) (H R : Point K A c)
    (hr : R ≠ -R) (B : Raw K) (T : Point K A c) (i : ℕ) (hi : i < 4) :
    coeff i (cut M H R B T) = hit B ((translated hc M H 0 R hr).row T i) := by
  unfold cut
  rw [show T-H=T-(0+H) by rw [zero_add],show T+R-H = T-(0+H-R) by abel]
  exact Covers.coeff_section _ _ _ (project_coord M (coord _)) (project_coord M (coord _)) hi

theorem plane_order_lower (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H R : Point K A c) (hr : R ≠ -R)
    (P Q U V : Point K A c) (B : Raw K)
    (hv : (translated hc M H 0 R hr).Vanishes B (four P Q U V))
    (T : Point K A c) :
    ((four P Q U V).count T : ℕ∞) ≤ (cut M H R B T).order := by
  apply nat_le_order
  intro i hi
  rw [cut_coeff hc M H R hr B T i (hi.trans_le (four_bound _ _ _ _ _))]
  exact hv T i hi

theorem plane_order_lt_four (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R)
    (P Q U V : Point K A c) (B : Raw K) (hB : B.Nonzero)
    (hv : (translated hc M H 0 R hr).Vanishes B (four P Q U V))
    (T : Point K A c) (ht : (four P Q U V).count T < 4) :
    (cut M H R B T).order = ((four P Q U V).count T : ℕ∞) := by
  refine le_antisymm (order_le _ ?_) (plane_order_lower hc M H R hr P Q U V B hv T)
  rw [cut_coeff hc M H R hr B T _ ht]
  exact Segre.exact_hit hc M H R L hr hl P Q U V B hB hv T ht

end Local
end BinaryCircle.Plane
