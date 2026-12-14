import BinaryCircle.RankMaps
import BinaryCircle.SphericalBasic

/-!
# The two-place rank sum

The conjugate pair of directions at the degree-two point is indexed
by the geometric directions fixed by the square of Frobenius. All
values of the spherical recurrence lie in an arbitrary commutative
ring. The formulas require no divisions in that ring.
-/

namespace BinaryCircle.Rank

open Finset

variable (R : Type*) [CommRing R] {F : Type*} [Field F]
  {q : ℕ} {μ : Finset (Option F)} {E D : Evaluation F}

theorem Rational.maps (hμ : Rational q μ) {x : Option F} (hx : x ∈ μ) :
    σ q x ∈ μ :=
  (hμ _).mpr (congrArg (σ q) ((hμ x).mp hx))

theorem sum_swap (hμ : Rational q μ) (hi : Function.Injective (σ (F := F) q))
    (E D : Evaluation F) :
    ∑ x ∈ μ, f (q:R) (b E D x (σ q x)) = ∑ x ∈ μ, f (q:R) (b D E x (σ q x)) := by
  refine Finset.sum_bij (fun x _ => σ q x) ?_ ?_ ?_ ?_
  · exact fun _ hx => hμ.maps hx
  · exact fun _ _ _ _ he => hi he
  · exact fun y hy => ⟨σ q y, hμ.maps hy, (hμ y).mp hy⟩
  · intro x hx
    rw [(hμ x).mp hx,b_flip E D]

/-- A rank-one map gives precisely one nonzero term. Its value covers
both the mixed-rank and the two rank-one cases. -/
theorem sum_one (hμ : Rational q μ) (hi : Function.Injective (σ (F := F) q))
    (hk : E.ker ⊓ D.ker = ⊥) (hs : Symmetric q E D) (he : r E = 1) :
    ∑ x ∈ μ, f (q:R) (b E D x (σ q x)) = 1-(q:R)*f (q:R) (r D) := by
  obtain ⟨x,hx,hsupp,hxy,_⟩ := rank_one_symmetric hk he hs hi
  rw [Finset.sum_eq_single_of_mem x ((hμ _).mpr hx),hxy,add_comm,f_succ]
  intro y _ hy
  rw [not_ne_iff.mp (fun h => hy ((hsupp y).mp h)),f_zero]

variable [IsAlgClosed F]

/-- Both maps invertible. All geometric intersections of the graph with
the conjugate diagonal are simple and rational. -/
theorem sum_invertible (hμ : Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hs : Symmetric q E D) (he : r E = 0) (hd : r D = 0) :
    ∑ x ∈ μ, f (q:R) (b E D x (σ q x)) = (q:R)+1 := by
  classical
  obtain ⟨U,hU⟩ := rank_projectivity he hd
  have hsym (x y : Option F) (hg : Graph U x y) : Graph U (σ q y) (σ q x) := by
    apply (hU _ _).1.mp
    rw [← hs x y]
    exact (hU _ _).1.mpr hg
  let S := μ.filter (fun x => Graph U x (σ q x))
  have hm (x : Option F) : x ∈ S ↔ Graph U x (σ q x) :=
    mem_filter.trans ⟨And.right, fun h => ⟨hμ.contains hsym h,h⟩⟩
  calc
    _ = ∑ x ∈ μ, if Graph U x (σ q x) then (1:R) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨h₁,h₂⟩ := hU x (σ q x)
      split
      · rename_i h
        have := h₁.mpr h
        rw [show b E D x (σ q x) = 1 by omega, f_one]
      · rename_i h
        rw [not_ne_iff.mp (mt h₁.mp h), f_zero]
    _ = ∑ _x ∈ S, (1:R) := (Finset.sum_filter _ _).symm
    _ = _ := by
      rw [sum_const,U.count hq hc S hm,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]

theorem sum_noninjective (hμ : Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hi : Function.Injective (σ (F := F) q))
    (hk : E.ker ⊓ D.ker = ⊥) (hs : Symmetric q E D) (he : r E ≠ 0) :
    ∑ x ∈ μ, f (q:R) (b E D x (σ q x)) =
      (q:R)+1-(q:R)*(f (q:R) (r E) + f (q:R) (r D)) := by
  have := r_le E
  rcases (show r E = 1 ∨ r E = 2 by omega) with h|h
  · rw [sum_one R hμ hi hk hs h,h,f_one]
    ring
  obtain ⟨hd,hall⟩ := zero_side hk h
  simp only [hall,h,hd,f_zero,f_one,f_two,Finset.sum_const,hμ.card hq hc,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  ring

/-- Equation (rank-sum), prior to restoring the common kernel. -/
theorem rank_sum (hμ : Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hi : Function.Injective (σ (F := F) q))
    (hk : E.ker ⊓ D.ker = ⊥) (hs : Symmetric q E D) :
    ∑ x ∈ μ, f (q:R) (b E D x (σ q x)) =
      (q:R)+1-(q:R)*(f (q:R) (r E) + f (q:R) (r D)) := by
  by_cases he : r E = 0
  · by_cases hd : r D = 0
    · rw [sum_invertible R hμ hq hc hs he hd,he,hd,f_zero,zero_add,mul_zero,sub_zero]
    rw [sum_swap R hμ hi,add_comm (f (q:R) (r E))]
    exact sum_noninjective R hμ hq hc hi (by rw [inf_comm]; exact hk) hs.flip hd
  exact sum_noninjective R hμ hq hc hi hk hs he

/-- Equation (rank-sum-restored), valid even at a nonreduced
coefficient ring. -/
theorem restored (hμ : Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hi : Function.Injective (σ (F := F) q))
    (hk : E.ker ⊓ D.ker = ⊥) (hs : Symmetric q E D) (c : ℕ) :
    ∑ x ∈ μ, f (q:R) (c + b E D x (σ q x)) =
      (q:R)+1-(q:R)*(f (q:R) (c+r E) + f (q:R) (c+r D)) := by
  have h : (-(q:R))^c = 1 - ((q:R)+1)*f (q:R) c := by
    rw [f_scale,sub_sub_cancel]
  simp only [f_add,sum_add_distrib,sum_const,← Finset.mul_sum,
    rank_sum R hμ hq hc hi hk hs,hμ.card hq hc,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_pow,h]
  ring

end BinaryCircle.Rank
