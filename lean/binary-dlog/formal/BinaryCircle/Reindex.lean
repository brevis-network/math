import BinaryCircle.Table

/-!
# Changing the labels of the circle equations

A calculation can use points over the supplied quadratic field while
the bundle and divisor proofs refer to geometric points. The two groups
are related by equivalences. The order of each list of degree-two
divisors and the order of the two entries of each divisor may change.
-/

namespace BinaryCircle

open BinaryHecke BinaryKummer BinaryHermite
open Square (remaining)

variable {T Γ X I T' Γ' X' I' R : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [AddCommGroup T'] [AddCommGroup Γ'] [CommRing R]

/-- Correspondence between all data used in individual equations. -/
structure Reindex (B : Data T Γ X I R) (C : Data T' Γ' X' I' R) where
  scalar : T ≃+ T'
  quadratic : Γ ≃+ Γ'
  line : X ≃ X'
  pair : T → I ≃ I'
  representative : ∀ j, scalar (B.b j) = C.b j
  trace : ∀ z, scalar (B.tr z) = C.tr (quadratic z)
  character : ∀ z, B.χ z = C.χ (quadratic z)
  partner : ∀ j z, quadratic (B.partner j z) = C.partner j (quadratic z)
  label : ∀ j z, line (B.label j z) = C.label j (quadratic z)
  divisor : ∀ t i,
    (quadratic (B.pair t i).1,quadratic (B.pair t i).2) = C.pair (scalar t) (pair t i) ∨
    (quadratic (B.pair t i).2,quadratic (B.pair t i).1) = C.pair (scalar t) (pair t i)
  mult : ∀ j a i k x, B.mult j a i k x =
    C.mult j (scalar a) (pair (B.b j-a) i) (pair (B.b j+a) k) (line x)

namespace Reindex

variable {B : Data T Γ X I R} {C : Data T' Γ' X' I' R} (e : Reindex B C)

theorem theta (v : T' → R) (j : Bool) (t : Γ) :
    B.theta (v ∘ e.scalar) j t = C.theta v j (e.quadratic t) := by
  rw [Data.theta,Data.theta,e.character,Function.comp_apply,map_sub,e.representative,e.trace]

theorem total (v : T' → R) (j : Bool) (t : T) (i : I) :
    B.total (v ∘ e.scalar) j t i = C.total v j (e.scalar t) (e.pair t i) := by
  rw [Data.total,Data.total,e.theta,e.theta]
  rcases e.divisor t i with h|h
  · rw [← h]
  · rw [← h,add_comm]

variable [Fintype X] [Fintype X']

theorem sum (p : Bool → X' → R) (j : Bool) (a : T) (i k : I) :
    (∑ x, (B.mult j a i k x : R) * p j (e.line x)) =
      ∑ y, (C.mult j (e.scalar a) (e.pair (B.b j-a) i) (e.pair (B.b j+a) k) y : R) * p j y :=
  Fintype.sum_equiv e.line _ _ fun x => by rw [e.mult]

theorem solves (v : T' → R) (p : Bool → X' → R) :
    B.Solves (v ∘ e.scalar) (fun j x => p j (e.line x)) ↔ C.Solves v p := by
  constructor
  · intro h
    constructor
    · intro t
      obtain ⟨a,rfl⟩ := e.scalar.surjective t
      simpa only [Function.comp_apply,map_neg] using h.even a
    · intro j t
      obtain ⟨w,rfl⟩ := e.quadratic.surjective t
      simpa only [e.label,e.theta,e.partner] using h.fiber j w
    · intro j a i k
      obtain ⟨b,rfl⟩ := e.scalar.surjective a
      obtain ⟨i,rfl⟩ := (e.pair (B.b j-b)).surjective i
      obtain ⟨k,rfl⟩ := (e.pair (B.b j+b)).surjective k
      simpa only [e.sum,e.total,map_add,map_sub,e.representative] using h.circle j b i k
  · intro h
    constructor
    · exact fun t => by simpa only [Function.comp_apply,map_neg] using h.even (e.scalar t)
    · intro j t
      rw [e.label,e.theta,e.theta,e.partner,h.fiber]
    · intro j a i k
      rw [e.sum,e.total,e.total,map_sub,map_add,e.representative,h.circle]

end Reindex

namespace Plan

variable {K E : Type*} [Field K] [AddCommGroup E] {q n d : ℕ}
  {D : Elliptic.Data q d E K}
  {B : Plan n D T Γ X I} {C : Plan n D T' Γ' X' I'}
  [Fintype X] [Fintype X']

/-- Transport the two proof obligations in opposite directions.
No change in the choice of a true logarithm or scaling is needed. -/
theorem Relations.reindex (h : C.Relations) (e : Reindex B.data C.data)
    (hm : C.map = e.scalar ∘ B.map) : B.Relations where
  comparison hl := by
    intro d p d' p' h₁ h₂
    have push {v : T → ZMod (remaining n q)} {f : Bool → X → ZMod (remaining n q)}
        (hf : B.data.Solves v f) :
        C.data.Solves (v ∘ e.scalar.symm) (fun j y => f j (e.line.symm y)) := by
      apply (e.solves _ _).mp
      simpa only [Function.comp_def,AddEquiv.symm_apply_apply,Equiv.symm_apply_apply] using hf
    intro a b
    simpa only [Function.comp_apply,AddEquiv.symm_apply_apply] using
      h.comparison hl _ _ _ _ (push h₁) (push h₂) (e.scalar a) (e.scalar b)
  reference hl W := by
    obtain ⟨v,p,hp,hr⟩ := h.reference hl W
    rw [hm] at hr
    exact ⟨_,_,(e.solves v p).mpr hp,hr⟩

end Plan
end BinaryCircle
