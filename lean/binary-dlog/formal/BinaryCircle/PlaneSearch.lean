import BinaryCircle.PlaneRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Recovering a plane from three independent constraints

Four signed three-by-three minors give its coefficients. Independence
of the constraints ensures a nonzero output. Any other nonzero solution
is a scalar multiple, so the induced projective multiplicities agree.
-/

namespace BinaryCircle.Plane

open Matrix

variable {K : Type*} [Field K] {q : ℕ} {r s t : Row K} {B : Raw K}

private def frame (x r s t : Row K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![x,r,s,t]

/-- Signed minor obtained by deleting the specified column. -/
def signedMinor (r s t : Row K) (i : Fin 4) : K :=
  (-1)^i.val * ((frame 0 r s t).submatrix Fin.succ i.succAbove).det

def cofactors (r s t : Row K) : Raw K :=
  let c := signedMinor r s t
  ⟨c 0,c 1,c 2,c 3⟩

private theorem cofactor_hit (r s t x : Row K) :
    hit (cofactors r s t) x = (frame x r s t).det := by
  have hh : hit (cofactors r s t) x = ∑ i, signedMinor r s t i * x i := by
    rw [Fin.sum_univ_four]
    rfl
  rw [hh,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro i _
  have he : (frame x r s t).submatrix Fin.succ i.succAbove =
      (frame 0 r s t).submatrix Fin.succ i.succAbove := by
    ext j k
    rfl
  rw [he,signedMinor,show frame x r s t 0 i = x i from rfl]
  ring

theorem cofactors_zero (r s t : Row K) :
    hit (cofactors r s t) r = 0 ∧ hit (cofactors r s t) s = 0 ∧
      hit (cofactors r s t) t = 0 := by
  rw [cofactor_hit,cofactor_hit,cofactor_hit]
  exact ⟨Matrix.det_zero_of_row_eq (by decide : (0:Fin 4) ≠ 1) rfl,
    Matrix.det_zero_of_row_eq (by decide : (0:Fin 4) ≠ 2) rfl,
    Matrix.det_zero_of_row_eq (by decide : (0:Fin 4) ≠ 3) rfl⟩

theorem Free.independent (h : Free r s t) : LinearIndependent K ![r,s,t] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  have h₀ := h (g 0) (g 1) (g 2) (fun j => congrFun hg j)
  fin_cases i
  · exact h₀.1
  · exact h₀.2.1
  · exact h₀.2.2

private theorem Free.complete (h : Free r s t) : ∃ x : Row K, IsUnit (frame x r s t) := by
  have ht : ∃ x : Row K, x ∉ Submodule.span K (Set.range ![r,s,t]) := by
    by_contra! he
    have hv : Submodule.span K (Set.range ![r,s,t]) = ⊤ :=
      top_unique (fun x _ => he x)
    have hd := finrank_span_eq_card h.independent
    rw [hv,finrank_top,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hd
    contradiction
  obtain ⟨x,hx⟩ := ht
  refine ⟨x,Matrix.linearIndependent_rows_iff_isUnit.mp ?_⟩
  exact linearIndependent_finCons.mpr ⟨h.independent,hx⟩

theorem cofactors_ne (h : Free r s t) : (cofactors r s t).Nonzero := by
  obtain ⟨x,hx⟩ := h.complete
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hx
  rw [← cofactor_hit] at hn
  by_contra h0
  simp only [Raw.Nonzero,ne_eq,not_or,not_not] at h0
  exact hn.ne_zero (by simp [hit,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2])

private def entries (B : Raw K) : Row K := ![B.e,B.t,B.u,B.f]

omit [Field K] in
private theorem entries_injective : Function.Injective (entries (K := K)) := by
  intro A B he
  exact Raw.ext (congrFun he 0) (congrFun he 1) (congrFun he 2) (congrFun he 3)

private theorem entries_ne (h : B.Nonzero) : entries B ≠ 0 := by
  intro hz
  rcases h with h₁|h₂|h₃|h₄
  · exact h₁ (congrFun hz 0)
  · exact h₂ (congrFun hz 1)
  · exact h₃ (congrFun hz 2)
  · exact h₄ (congrFun hz 3)

private theorem dot_entries (x : Row K) (B : Raw K) : x ⬝ᵥ entries B = hit B x := by
  rw [dotProduct,Fin.sum_univ_four]
  change x 0 * B.e + x 1 * B.t + x 2 * B.u + x 3 * B.f = _
  rw [hit]
  ring

private theorem frame_entries (x : Row K) (hr : hit B r = 0)
    (hs : hit B s = 0) (ht : hit B t = 0) :
    frame x r s t *ᵥ entries B = ![hit B x,0,0,0] := by
  funext i
  change frame x r s t i ⬝ᵥ entries B = _
  rw [dot_entries]
  fin_cases i
  · rfl
  · exact hr
  · exact hs
  · exact ht

theorem hit_scaled_coeffs (B : Raw K) (c : K) (r : Row K) :
    hit (B.scale c) r = c * hit B r := by
  simp only [Raw.scale,hit]
  ring

/-- The result is independent of which nonzero representative is used
for the geometric plane section. -/
theorem cofactors_scale (h : Free r s t) (hB : B.Nonzero) (hr : hit B r = 0)
    (hs : hit B s = 0) (ht : hit B t = 0) :
    ∃ u : K, u ≠ 0 ∧ cofactors r s t = B.scale u := by
  obtain ⟨x,hx⟩ := h.complete
  have hn : hit (cofactors r s t) x ≠ 0 := by
    rw [cofactor_hit]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hx).ne_zero
  have hb : hit B x ≠ 0 := by
    intro hz
    apply entries_ne hB
    apply Matrix.mulVec_injective_of_isUnit hx
    rw [frame_entries x hr hs ht,hz,Matrix.mulVec_zero]
    funext i
    fin_cases i <;> rfl
  let u := hit (cofactors r s t) x / hit B x
  refine ⟨u,div_ne_zero hn hb,entries_injective ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := cofactors_zero r s t
  apply Matrix.mulVec_injective_of_isUnit hx
  rw [frame_entries x h₁ h₂ h₃,frame_entries (B := B.scale u) (r := r) (s := s) (t := t) x
    (by rw [hit_scaled_coeffs,hr,mul_zero]) (by rw [hit_scaled_coeffs,hs,mul_zero])
    (by rw [hit_scaled_coeffs,ht,mul_zero]),hit_scaled_coeffs]
  rw [show u = _ / _ from rfl,div_mul_cancel₀ _ hb]

theorem cofactors_mult [DecidableEq K] (h : Free r s t) (hB : B.Nonzero)
    (hr : hit B r = 0) (hs : hit B s = 0) (ht : hit B t = 0) (x : Option K) :
    (cofactors r s t).mult q x = B.mult q x := by
  obtain ⟨u,hu,he⟩ := cofactors_scale h hB hr hs ht
  rw [he,B.scale_mult hu]

theorem Raw.Nonzero.star (hn : B.Nonzero) (q : ℕ) : (B.star q).Nonzero := by
  rcases hn with he | ht | hu | hf
  · exact Or.inl (pow_ne_zero q he)
  · exact Or.inr (Or.inr (Or.inl (pow_ne_zero q ht)))
  · exact Or.inr (Or.inl (pow_ne_zero q hu))
  · exact Or.inr (Or.inr (Or.inr (pow_ne_zero q hf)))

theorem Raw.scale_scale (B : Raw K) (x y : K) : (B.scale x).scale y = B.scale (y*x) := by
  ext <;> simp [Raw.scale,mul_assoc]

theorem Raw.scale_one (B : Raw K) : B.scale 1 = B := by
  ext <;> simp [Raw.scale]

theorem Raw.star_scale (B : Raw K) (q : ℕ) (c : K) :
    (B.scale c).star q = (B.star q).scale (c^q) := by
  ext <;> simp [Raw.star,Raw.scale,mul_pow]

theorem Raw.Compatible.scale (h : B.Compatible q) {c : K} (hc : c ≠ 0) :
    (B.scale c).Compatible q := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨c^q*u/c,div_ne_zero (mul_ne_zero (pow_ne_zero q hc) hu) hc,?_⟩
  rw [Raw.star_scale,he,Raw.scale_scale,Raw.scale_scale,div_mul_cancel₀ _ hc]

/-- If conjugate interchange preserves the three equations on the
computed representative, its projective class is rational. -/
theorem cofactors_compatible (h : Free r s t)
    (hr : hit ((cofactors r s t).star q) r = 0)
    (hs : hit ((cofactors r s t).star q) s = 0)
    (ht : hit ((cofactors r s t).star q) t = 0) :
    (cofactors r s t).Compatible q := by
  obtain ⟨u,hu,he⟩ := cofactors_scale h ((cofactors_ne h).star q) hr hs ht
  refine ⟨u⁻¹,inv_ne_zero hu,?_⟩
  have hh := congrArg (fun A : Raw K => A.scale u⁻¹) he
  rw [Raw.scale_scale,inv_mul_cancel₀ hu,Raw.scale_one] at hh
  exact hh.symm

end BinaryCircle.Plane
