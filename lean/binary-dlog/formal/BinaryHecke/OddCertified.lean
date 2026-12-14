import BinaryHecke.OddSolve
import BinaryHecke.OddVerify

/-!
# Certifying the odd-operator solver

A primitive reference solution and the vanishing of the scalar minors
suffice. The full kernel may have additional directions supported on
the function columns. All conclusions concern the actual projected
output of the algorithm or an independently supplied accepted witness.
-/

namespace BinaryHecke.OddCertified

open BinaryLog.Linear BinaryKummer BinaryKummer.Presentation OddPairing

variable {F I J : Type*} {L : ℕ} [Fintype F] [Fintype I]

/-- Only scalar projections of solutions enter the pairing argument. -/
abbrev Compatible (R : J → Vec L (F ⊕ I)) : Prop :=
  ∀ x y : Vec L (F ⊕ I), (∀ j, R j ⬝ᵥ x = 0) → (∀ j, R j ⬝ᵥ y = 0) →
    Cross (x ∘ Sum.inr) (y ∘ Sum.inr)

variable [NeZero L] (R : J → Vec L (F ⊕ I))

/-- Every accepted witness gives the correct scalar projection up to
a single unit, regardless of how it was produced. -/
theorem accepted_correct (rows : List J) (hr : ∀ j, j ∈ rows)
    (z : Vec L (F ⊕ I)) (hz : ∀ j, R j ⬝ᵥ z = 0)
    (hp : Primitive (z ∘ Sum.inr)) (hc : Compatible R)
    (t : Vec L (F ⊕ I) × Vec L I) (ht : OddSolve.accepts R rows t = true) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ i, t.1 (.inr i) = a * z (.inr i) := by
  obtain ⟨hy, hw⟩ := (OddSolve.accepts_iff R rows hr t).mp ht
  obtain ⟨v, hv⟩ := primitive_certificate hp
  exact unit_multiple (hc z t.1 hz hy) hv hw

variable [DecidableEq F] [DecidableEq I] (rows : List J) (fs : List F) (ops : List I)
  (hr : ∀ j, j ∈ rows) (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops)

include hr hf hi

/-- Existence of one primitive scalar projection guarantees acceptance
by the finite verifier. -/
theorem accepts (z : Vec L (F ⊕ I)) (hz : ∀ j, R j ⬝ᵥ z = 0)
    (hp : Primitive (z ∘ Sum.inr)) :
    OddSolve.accepts R rows (OddSolve.solve R rows fs ops) = true := by
  obtain ⟨w, hw⟩ := primitive_certificate hp
  exact (OddSolve.accepts_solve_iff R rows fs ops hr hf hi).mpr ⟨z, w, hz, hw⟩

/-- The factorization-free computation solves the full system. Its
scalar coordinates are a common unit multiple of the reference ones. -/
theorem solve_correct (z : Vec L (F ⊕ I)) (hz : ∀ j, R j ⬝ᵥ z = 0)
    (hp : Primitive (z ∘ Sum.inr)) (hc : Compatible R) :
    (∀ j, R j ⬝ᵥ (OddSolve.solve R rows fs ops).1 = 0) ∧
      ∃ a : ZMod L, IsUnit a ∧ ∀ i,
        (OddSolve.solve R rows fs ops).1 (.inr i) = a * z (.inr i) := by
  have ht := accepts R rows fs ops hr hf hi z hz hp
  exact ⟨((OddSolve.accepts_iff R rows hr _).mp ht).1, accepted_correct R rows hr z hz hp hc _ ht⟩

variable {E : Type*} [AddCommGroup E] {t : E → ZMod L} {φ : E → I}

omit hr hf hi [Fintype I] [DecidableEq I] [NeZero L] in
/-- Replacing the scalar vector by a unit multiple preserves the
relative table, including the coefficient at the origin. -/
theorem relative_scale {x y : I → ZMod L} (hx : Bridge.Relative φ x t)
    {a : ZMod L} (ha : IsUnit a) (he : ∀ i, y i = a * x i) : Bridge.Relative φ y t := by
  obtain ⟨b, hb, hv⟩ := hx
  refine ⟨a*b, ha.mul hb, fun u hu => ?_⟩
  rw [mul_assoc, ← hv u hu]
  simp only [Residues.pairValue, Function.comp_apply, he]
  ring

theorem solve_relative (z : Vec L (F ⊕ I)) (hz : ∀ j, R j ⬝ᵥ z = 0)
    (hp : Primitive (z ∘ Sum.inr)) (hc : Compatible R)
    (hv : Bridge.Relative φ (z ∘ Sum.inr) t) :
    Bridge.Relative φ ((OddSolve.solve R rows fs ops).1 ∘ Sum.inr) t := by
  obtain ⟨_, a, ha, he⟩ := solve_correct R rows fs ops hr hf hi z hz hp hc
  exact relative_scale hv ha he

section Table

variable {n a s q N C : ℕ} {Base Index K : Type*} [Field Base] [Field Index] [Field K]
  [Fintype Base] [Fintype Index] [CharP K 2] [PerfectRing K 2]
  {D : Elliptic.Data q N E K} {H : K} {T : Finish.Plan a N Base Index E K}
  {φ : D.twist → I}

omit [NeZero L] in
/-- A true relative solution is automatically primitive, so it is
unnecessary to postulate a Bézout witness on that solution. -/
theorem relative (P : Parameters.Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (Parameters.remaining n q C))
    (M : J → Vec (Parameters.remaining n q C) (F ⊕ I))
    (h : ∃ z : Vec (Parameters.remaining n q C) (F ⊕ I), (∀ j, M j ⬝ᵥ z = 0) ∧
      Bridge.Relative φ (z ∘ Sum.inr) (Bridge.target D W)) (hc : Compatible M) :
    Bridge.Relative φ ((OddSolve.solve M rows fs ops).1 ∘ Sum.inr) (Bridge.target D W) := by
  let _ : NeZero (Parameters.remaining n q C) := ⟨P.remaining_pos.ne'⟩
  obtain ⟨z, hz, hv⟩ := h
  exact solve_relative M rows fs ops hr hf hi z hz
    (OddVerify.relative_primitive P hT W hv) hc hv

omit [NeZero L] in
/-- The logarithm table extracted from the computed scalar columns
meets the decoder's relative-logarithm specification. -/
theorem point_table [DecidableEq E]
    (P : Parameters.Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (Parameters.remaining n q C))
    (M : J → Vec (Parameters.remaining n q C) (F ⊕ I))
    (h : ∃ z : Vec (Parameters.remaining n q C) (F ⊕ I), (∀ j, M j ⬝ᵥ z = 0) ∧
      Bridge.Relative φ (z ∘ Sum.inr) (Bridge.target D W)) (hc : Compatible M) :
    Finish.Relative D W (Bridge.extract D φ ((OddSolve.solve M rows fs ops).1 ∘ Sum.inr)) := by
  obtain ⟨b, hb, he⟩ := relative rows fs ops hr hf hi P hT W M h hc
  refine ⟨b, hb, fun u hu hπ => ?_⟩
  rw [Bridge.extract, dif_pos hπ]
  exact he ⟨u, hπ⟩ (fun h₀ => hu (congrArg Subtype.val h₀))

end Table

end BinaryHecke.OddCertified
