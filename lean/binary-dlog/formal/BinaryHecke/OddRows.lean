import BinaryHecke.OddPairing
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The odd pairing on rectangular rows

The input space contains the compactly supported unknown functions.
The output space may be larger, e.g. all rows up to the one-step
boundary. The old vector and the bilinear form live on this larger
space. The candidate is never required to be cuspidal.
-/

namespace BinaryHecke.OddRows

open Matrix OddPairing

variable {R A I V W : Type*} [CommRing R] [CommRing A] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Mixed pairing conditions on the rectangular operators. -/
structure Hyp (B : LinearMap.BilinForm R W) (T : I → V →ₗ[R] W) (h : W) (m : R) : Prop where
  left : ∀ i x, B (T i x) h = 0
  right : ∀ i x, B h (T i x) = 0
  mixed : ∀ i j x y, B (T i x) (T j y) = B (T j x) (T i y)
  ne : m ≠ 0
  norm : ∃ u : R, IsUnit u ∧ B h h = m * u

/-- A full space of compactly supported functions can give the
rectangular identities just by restriction of the images. -/
theorem of_ambient {S : Type*} [AddCommGroup S] [Module R S]
    {B : LinearMap.BilinForm R S} {U : I → Module.End R S} {w : S} {m : R}
    (H : OddPairing.Hyp B U w m) (a : V →ₗ[R] S) (b : W →ₗ[R] S)
    (T : I → V →ₗ[R] W) (h : W) (hh : b h = w) (ht : ∀ i x, b (T i x) = U i (a x)) :
    Hyp (B.compl₁₂ b b) T h m := by
  refine ⟨?_, ?_, ?_, H.ne, ?_⟩
  · intro i x
    change B (b (T i x)) (b h) = 0
    rw [ht, hh, H.adj, H.kill, map_zero]
  · intro i x
    change B (b h) (b (T i x)) = 0
    rw [ht, hh, ← H.adj, H.kill, map_zero, LinearMap.zero_apply]
  · intro i j x y
    change B (b (T i x)) (b (T j y)) = B (b (T j x)) (b (T i y))
    rw [ht, ht, ht, ht, H.adj, H.comm, ← H.adj]
  · change ∃ u : R, IsUnit u ∧ B (b h) (b h) = m*u
    rw [hh]
    exact H.norm

/-- Integral divisibility errors for a rectangular image. -/
def Approx (T : I → V →ₗ[R] W) (h : W) (m : R) (x : V) (d : I → R) : Prop :=
  ∀ i, ∃ r : W, T i x - d i • h = m • r

section General

variable [IsDomain R] {B : LinearMap.BilinForm R W} {T : I → V →ₗ[R] W} {h : W} {m : R}
  {x y : V} {d d' : I → R}

theorem Hyp.minor_dvd (H : Hyp B T h m) (hx : Approx T h m x d) (hy : Approx T h m y d')
    (i j : I) : m ∣ d i * d' j - d j * d' i :=
  minor_dvd_of_mixed (B := B) (h := h) (fun k => T k x) (fun k => T k y)
    (fun k => H.left k x) (fun k => H.right k y) (fun k l => H.mixed k l x y)
    H.ne H.norm hx hy i j

theorem Hyp.cross (H : Hyp B T h m) (ρ : R →+* A) (hρ : ρ m = 0)
    (hx : Approx T h m x d) (hy : Approx T h m y d') : Cross (ρ ∘ d) (ρ ∘ d') :=
  cross_of_dvd ρ hρ (H.minor_dvd hx hy)

end General

section Matrices

variable {F X : Type*} [Fintype F] {M : I → Matrix X F R} {h : X → R} {m : R}
  {B : LinearMap.BilinForm R (X → R)}

/-- Lift any solution entry by entry. A different error vector is
allowed for every operator, including at the added boundary rows. -/
theorem lift_rows (ρ : R →+* A) (hs : Function.Surjective ρ) (hk : ∀ a, ρ a = 0 ↔ m ∣ a)
    {x : F → A} {d : I → A} (hx : ∀ i, (M i).map ρ *ᵥ x = d i • (ρ ∘ h)) :
    ∃ (u : F → R) (a : I → R), ρ ∘ u = x ∧ ρ ∘ a = d ∧
      Approx (fun i => (M i).mulVecLin) h m u a := by
  choose u hu using fun f => hs (x f)
  choose a ha using fun i => hs (d i)
  have he : ρ ∘ u = x := funext hu
  refine ⟨u, a, he, funext ha, fun i => ?_⟩
  have hd (t : X) : m ∣ (M i *ᵥ u) t - a i * h t := by
    apply (hk _).mp
    rw [map_sub, map_mul, RingHom.map_mulVec, he, hx, ha]
    exact sub_self _
  choose z hz using hd
  exact ⟨z, funext hz⟩

variable [IsDomain R]

/-- Cross multiplication for the projected scalar columns of any two
solutions of the reduced rectangular rows. -/
theorem Hyp.cross_rows (H : Hyp B (fun i => (M i).mulVecLin) h m)
    (ρ : R →+* A) (hs : Function.Surjective ρ) (hk : ∀ a, ρ a = 0 ↔ m ∣ a)
    {x y : F → A} {d d' : I → A}
    (hx : ∀ i, (M i).map ρ *ᵥ x = d i • (ρ ∘ h))
    (hy : ∀ i, (M i).map ρ *ᵥ y = d' i • (ρ ∘ h)) :
    Cross d d' := by
  obtain ⟨u, a, _, ha, hu⟩ := lift_rows ρ hs hk hx
  obtain ⟨v, b, _, hb, hv⟩ := lift_rows ρ hs hk hy
  rw [← ha, ← hb]
  exact H.cross ρ ((hk m).mpr (dvd_refl _)) hu hv

end Matrices

end BinaryHecke.OddRows
