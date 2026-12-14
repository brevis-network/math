import BinaryCircle.WeightModelMap
import BinaryHecke.AntiLang

/-!
# Pullback of rational functions along the Lang map

The secant from πP to −P computes both coordinates outside the two
finite fixed-point sets. On this cofinite domain the resulting field
homomorphism preserves every regular value.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke BinaryHecke.Model Plane.Local
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k]
    [DecidableEq L] [CharP k 2] [CharP L 2] [IsAlgClosed L] {C : k} {q : ℕ}

local notation "W" A => ((curve A C)⁄L)

theorem lang_field (A : k) (hc : C ≠ 0) (hk : Fintype.card k = q) :
    let φ := π L A C - AddMonoidHom.id (Point L A C)
    let X := fieldX (W A)
    let Y := fieldY (W A)
    let r := (Y^q+(Y+X))/(X^q+X)
    ∃ ρ : (W A).FunctionField →+* (W A).FunctionField,
      (∀ a, ρ (coefficient (W A) a) = coefficient (W A) a) ∧
      ρ X = r^2+r+X^q+X+coefficient (W A) (algebraMap k L A) ∧
      ∃ s : Set (Point L A C), sᶜ.Finite ∧
        ∀ P ∈ s, ∃ (hp : P ≠ 0) (hp' : φ P ≠ 0),
          ∀ f a, Regular (ev (φ P) hp') f a → Regular (ev P hp) (ρ f) a := by
  intro φ X Y r
  let _ := infinite_points (L := L) A hc
  let s := {P : Point L A C | π L A C P ≠ P ∧ π L A C P ≠ -P}
  have hs : sᶜ.Finite := by
    apply ((fixed_finite A hc).union (AntiLang.anti_finite A hc)).subset
    intro P hP
    by_cases he : π L A C P = P
    · exact Or.inl he
    exact Or.inr (by_contra fun h => hP ⟨he,h⟩)
  have hf (P) (hP : P ∈ s) : P ≠ 0 ∧ φ P ≠ 0 := by
    refine ⟨fun h => hP.1 (by rw [h, map_zero]), ?_⟩
    exact sub_ne_zero.mpr hP.1
  have hn (P) (hP : P ∈ s) : π L A C P ≠ 0 :=
    (map_ne_zero_iff _ frob_injective).mpr (hf P hP).1
  have hd (P) (hP : P ∈ s) : x (π L A C P) + x (-P) ≠ 0 := by
    rw [x_neg]
    intro he
    exact (pair _ _ (hn P hP) (hf P hP).1 (CharTwo.add_eq_zero.mp he)).elim hP.1 hP.2
  have hr (P) (hP : P ∈ s) : Regular (ev P (hf P hP).1) r
      ((y (π L A C P) + y (-P))/(x (π L A C P) + x (-P))) := by
    have hx := fieldX_regular (hf P hP).1
    have hy := fieldY_regular (hf P hP).1
    have h := hd P hP
    rw [x_frob, x_neg, hk] at h
    rw [x_frob, y_frob, x_neg, y_neg, hk]
    exact ((hy.power q).add (hy.add hx)).div ((hx.power q).add hx) h
  let u := r^2 + r + X^q + X + coefficient (W A) (algebraMap k L A)
  let v := Y^q + u + r * (u + X^q)
  have hu (P) (hP : P ∈ s) : Regular (ev P (hf P hP).1) u (x (φ P)) := by
    change Regular _ _ (x (π L A C P + -P))
    rw [(secant _ _ (hn P hP) (neg_ne_zero.mpr (hf P hP).1) (hd P hP)).2]
    have hx := fieldX_regular (hf P hP).1
    have hx' : Regular (ev P (hf P hP).1) (X^q) (x (π L A C P)) := by
      rw [x_frob, hk]
      exact hx.power q
    have hx'' : Regular (ev P (hf P hP).1) X (x (-P)) := by rw [x_neg]; exact hx
    have h := hr P hP
    exact ((((h.power 2).add h).add hx').add hx'').add (regular_coeff _ _)
  have hv (P) (hP : P ∈ s) : Regular (ev P (hf P hP).1) v (y (φ P)) := by
    change Regular _ _ (y (π L A C P + -P))
    rw [secant_y _ _ (hn P hP) (neg_ne_zero.mpr (hf P hP).1) (hd P hP)]
    have hx : Regular (ev P (hf P hP).1) (X^q) (x (π L A C P)) := by
      rw [x_frob, hk]
      exact (fieldX_regular _).power q
    have hy : Regular (ev P (hf P hP).1) (Y^q) (y (π L A C P)) := by
      rw [y_frob, hk]
      exact (fieldY_regular _).power q
    exact (hy.add (hu P hP)).add ((hr P hP).mul ((hu P hP).add hx))
  obtain ⟨ρ,hs',h₁,_,hρ⟩ := field_of_regular hc hc φ s
    (infinite_image_of_cofinite (lang_surjective A hc) hs) hf u v hu hv
  exact ⟨ρ,hs',h₁,s,hs,fun P hP => ⟨(hf P hP).1,(hf P hP).2,hρ P hP⟩⟩

end BinaryCircle.Weight.Divisors.Weierstrass
