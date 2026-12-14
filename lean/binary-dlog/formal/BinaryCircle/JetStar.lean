import BinaryCircle.JetOps
import BinaryCircle.JetRows
import BinaryCircle.PlaneSearch
import Mathlib.Tactic.LinearCombination

/-!
# Conjugate interchange preserves plane-section multiplicities

Vanishing through degree three is unchanged by projective unit factors.
Reversing the parameter adds the first coefficient to both the second
and the third. The two mixed first-order terms at order three cancel
in characteristic two. Conjugation therefore transports all four tests.
-/

namespace BinaryCircle.Plane

variable {K : Type*} [Field K] {q n : ℕ}

namespace Jet

/-- The initial segment of zero coefficients of one local section. -/
def ZeroThrough (B : Raw K) (J L : Jet K) (n : ℕ) : Prop :=
  ∀ i < n, hit B (J.row L i) = 0

private theorem add_left (B : Raw K) (u v w : K × K) :
    hit B (segre (u+v) w) = hit B (segre u w) + hit B (segre v w) := by
  simp only [hit_segre,Prod.fst_add,Prod.snd_add]
  ring

private theorem add_right (B : Raw K) (u v w : K × K) :
    hit B (segre u (v+w)) = hit B (segre u v) + hit B (segre u w) := by
  simp only [hit_segre,Prod.fst_add,Prod.snd_add]
  ring

private theorem scale_left (B : Raw K) (a : K) (u v : K × K) :
    hit B (segre (a • u) v) = a * hit B (segre u v) := by
  simp only [hit_segre,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private def transpose (B : Raw K) : Raw K := ⟨B.e,B.u,B.t,B.f⟩

private theorem swap_segre (B : Raw K) (u v : K × K) :
    hit (transpose B) (segre v u) = hit B (segre u v) := by
  simp only [hit_segre,transpose]
  ring

private theorem swap (B : Raw K) (J L : Jet K) (i : ℕ) :
    hit (transpose B) (L.row J i) = hit B (J.row L i) := by
  rcases i with _|(_|(_|(_|i)))
  · exact swap_segre _ _ _
  · simp only [row,hit_add,swap_segre]; ring
  · simp only [row,hit_add,swap_segre]; ring
  · simp only [row,hit_add,swap_segre]; ring
  · simp [row,hit]

variable {J L J' L' : Jet K} {B : Raw K}

theorem ZeroThrough.unit_left (h : ZeroThrough B J L n) (hu : UnitMul J' J) :
    ZeroThrough B J' L n := by
  obtain ⟨a,b,c,d,_,he,hf,hg,hh⟩ := hu
  intro i hi
  rcases i with _|(_|(_|(_|i)))
  · have h₀ := h 0 (by omega)
    simp only [row,he,scale_left] at h₀ ⊢
    rw [h₀,mul_zero]
  · have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    simp only [row,hit_add,he,hf,add_left,scale_left] at h₀ h₁ ⊢
    linear_combination a*h₁ + b*h₀
  · have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    have h₂ := h 2 (by omega)
    simp only [row,hit_add,he,hf,hg,add_left,scale_left] at h₀ h₁ h₂ ⊢
    linear_combination a*h₂ + b*h₁ + c*h₀
  · have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    have h₂ := h 2 (by omega)
    have h₃ := h 3 (by omega)
    simp only [row,hit_add,he,hf,hg,hh,add_left,scale_left] at h₀ h₁ h₂ h₃ ⊢
    linear_combination a*h₃ + b*h₂ + c*h₁ + d*h₀
  · simp [row,hit]

theorem ZeroThrough.unit_right (h : ZeroThrough B J L n) (hu : UnitMul L' L) :
    ZeroThrough B J L' n := by
  have hs : ZeroThrough (transpose B) L J n := fun i hi => (swap B J L i).trans (h i hi)
  intro i hi
  rw [← swap]
  exact hs.unit_left hu i hi

variable [CharP K 2]

theorem ZeroThrough.flipped (h : ZeroThrough B J L n) :
    ZeroThrough B J.flip L.flip n := by
  intro i hi
  rcases i with _|(_|(_|(_|i)))
  · exact h _ hi
  · exact h _ hi
  · have h₁ := h 1 (by omega)
    have h₂ := h 2 (by omega)
    simp only [row,flip,hit_add,add_left,add_right] at h₁ h₂ ⊢
    linear_combination h₂ + h₁
  · have h₁ := h 1 (by omega)
    have h₃ := h 3 (by omega)
    have hm : hit B (segre J.first L.first) + hit B (segre J.first L.first) = 0 :=
      CharTwo.add_eq_zero.mpr rfl
    simp only [row,flip,hit_add,add_left,add_right] at h₁ h₃ ⊢
    linear_combination h₃ + h₁ + hm
  · simp [row,hit]

private theorem star_segre (B : Raw K) (hp : ∃ m : ℕ, q = 2^m) (u v : K × K) :
    hit (B.star q) (segre (bar q v) (bar q u)) = hit B (segre u v) ^ q := by
  simp only [hit_segre,Raw.star,bar,Plane.add_pow hp,mul_pow]
  ring

theorem star_row (B : Raw K) (hp : ∃ m : ℕ, q = 2^m) (J L : Jet K) (i : ℕ) :
    hit (B.star q) ((L.conj q).row (J.conj q) i) = hit B (J.row L i) ^ q := by
  rcases i with _|(_|(_|(_|i)))
  · exact star_segre _ hp _ _
  · simp only [row,conj,hit_add,star_segre B hp,Plane.add_pow hp]; ring
  · simp only [row,conj,hit_add,star_segre B hp,Plane.add_pow hp]; ring
  · simp only [row,conj,hit_add,star_segre B hp,Plane.add_pow hp]; ring
  · have hq : q ≠ 0 := by obtain ⟨m,rfl⟩ := hp; exact pow_ne_zero _ (by decide)
    simp [row,hit,zero_pow hq]

theorem ZeroThrough.star (h : ZeroThrough B J L n) (hp : ∃ m : ℕ, q = 2^m) :
    ZeroThrough (B.star q) (L.conj q) (J.conj q) n := by
  have hq : q ≠ 0 := by obtain ⟨m,rfl⟩ := hp; exact pow_ne_zero _ (by decide)
  intro i hi
  rw [star_row B hp,h i hi,zero_pow hq]

end Jet

namespace Covers

variable {G : Type*} [DecidableEq G] [CharP K 2] {D : Covers G K} {S : Multiset G}
  {B : Raw K}

/-- The conjugated plane cuts out at least the prescribed multiplicity
at every point. No enumeration of the ambient field enters this proof. -/
theorem star_vanishes (hp : ∃ m : ℕ, q = 2^m)
    (σ : G → G) (hσ : Function.Involutive σ)
    (hcount : ∀ P, S.count (σ P) = S.count P)
    (hL : ∀ P, Jet.UnitMul (D.left.jet (σ P)) (((D.right.jet P).conj q).flip))
    (hR : ∀ P, Jet.UnitMul (D.right.jet (σ P)) (((D.left.jet P).conj q).flip))
    (hB : D.Vanishes B S) : D.Vanishes (B.star q) S := by
  intro P i hi
  have h : Jet.ZeroThrough B (D.left.jet (σ P)) (D.right.jet (σ P)) (S.count (σ P)) :=
    hB (σ P)
  have hs := (((h.star hp).flipped.unit_left (hL (σ P))).unit_right (hR (σ P)))
  rw [hσ P,hcount P] at hs
  exact hs i hi

end Covers

end BinaryCircle.Plane
