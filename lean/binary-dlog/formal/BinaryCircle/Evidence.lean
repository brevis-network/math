import BinaryCircle.Report
import BinaryCircle.TrueCover
import BinaryHermite.OddModifications

/-!
# Geometric inputs for nonfailure

The two kinds of evidence are propositions independent of the requested
logarithm. They use distinct objects. The divisor side allows the source
and quotient groups to consist of geometric points, even if the input
extension does not contain the field of fourth degree. The incidence
side uses the finite modification counts in the square modulus.

No choice of geometric object from this file is made by the solver.
-/

namespace BinaryCircle.Plan

open BinaryHecke BinaryKummer BinaryHermite
open BinaryHermite.Square (remaining)
open BinaryHermite.OddHecke (Flags Catalog upperMatrix)
open BinaryCircle.Weight

variable {n a q d : ℕ} {K E T Γ X I : Type*} [Field K] [AddCommGroup E]
  [AddCommGroup T] [AddCommGroup Γ] [Fintype X]
  {D : Elliptic.Data q d E K} (B : Plan n D T Γ X I)

/-- Inputs for the divisor argument. The degree-zero principal divisor
criterion and invariant-function descent occur in Source and Cover.
The section condition requires the two ordinary divisor formulas and
agreement of the values on the lift orbit, before applying a logarithm. -/
inductive Sections (B : Plan n D T Γ X I) (u : (ZMod (remaining n q))ˣ) : Prop where
  | cover {E₀ E₁ Z Z₁ M F F₁ F₂ A H : Type}
      [AddCommGroup E₀] [AddCommGroup E₁] [AddCommGroup Z] [AddCommGroup Z₁]
      [CommGroup M] [CommGroup A] [AddCommGroup H] [Fintype H]
      {π : E₀ →+ E₀} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E₀} {Q : E₀}
      {pt : E₀ → Z} {pt₁ : E₁ → Z₁} {conjugate : Z₁ → Z₁}
      {div : F → Z} {div₁ : F₁ → Z₁} {ev : F → Kˣ} {κ : H →+ E₁}
      {m : ℕ} (hm : 0 < m) (hm' : m ≤ 2*q)
      (S : Source π Q pt div ev q m)
      (C : Cover S π₁ ν pt₁ conjugate div₁ κ A M)
      (V : QuadraticFunctions C F₂)
      (H₀ : Descent B.data π₁ ν Q (u^2)) (P₀ : Fibers B.data H₀.emb pt₁)
      (source : D.twist →+ E₀) (ψ : D.twist →+ T) (map_eq : B.map = ⇑ψ)
      (commute : ∀ x, ν (π₁ x) = π (ν x))
      (sections : ∀ j b i k, V.Section (P₀.graph q j b i k) (P₀.plane j b i k))
      (anti : ∀ x, π (source x) = -source x)
      (lift : ∀ x, ∃ t, ν (H₀.emb t) = source x ∧ B.data.tr t = -ψ x ∧ B.data.χ t = 1)
      (line : ∀ x : D.twist, x ≠ 0 → ∃ f,
        div f = pt (source x) + pt (-source x) - 2 • pt 0 ∧
          (ev f).val = D.alpha + D.x x.val) :
      Sections B u

variable {B} {u : (ZMod (remaining n q))ˣ}

theorem Sections.reference (H : B.Sections u) (s : Square n a q d)
    (valid : B.data.Valid q u) (W : Projection K (q^d-1) (remaining n q)) :
    ∃ v p, B.data.Solves v p ∧ Bridge.Relative B.map v (Bridge.target D W) := by
  have h₂ : IsUnit (2:ZMod (remaining n q)) := by
    simpa only [Nat.cast_ofNat] using
      s.small_unit (by decide : 0 < 2) (by have := s.q_pos; omega)
  cases H with
  | cover hm hm' S C V H₀ P₀ source ψ he hν hc hπ hl hx =>
    rw [he]
    exact of_cover D W C V H₀ P₀ source ψ valid
      ((Units.val_pow_eq_pow_val u 2).trans valid.square)
      h₂ s.sub_unit_reduced (s.small_unit hm hm') hν hc hπ hl hx

section Incidence
variable [Fintype T] [Fintype Γ] [DecidableEq Γ]

/-- The finite modification and incidence data. Counts records the
classification of all even sources in the two representative determinants.
The flag and reverse-row identities use full stabilizer multiplicities. -/
inductive Incidence (B : Plan n D T Γ X I) (s : Square n a q d) : Prop where
  | charts {Y U V F O W Z : Type}
      [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype F]
      [DecidableEq F] [Fintype V] [AddAction T W] [AddAction T O]
      (P : Flags Γ Y U V q s.lift.u)
      {ι : Z ↪ O} (C : Catalog T F ι) (source : U → W)
      (M : Modifications q T X W O) (support : M.Supported ι)
      (rows : BinaryHermite.OddHecke.Rows P
        (upperMatrix (remaining n q) C.tag source M.upper))
      (h : W → ZMod (remaining n q))
      (agrees : ∀ e, h (source e) = Square.reduce (remaining n q) (P.old e))
      (counts : M.Counts B.data h) :
      B.Incidence s

theorem Incidence.comparison {s : Square n a q d} (H : B.Incidence s)
    (hL : 1 < remaining n q) (valid : B.data.Valid q u)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card B.data.tr.ker ≤ 2*q) :
    B.data.Crosses := by
  cases H with
  | charts P C source M hs rows h hw hc =>
    exact B.data.crosses_of_modifications s hL valid hT hG P C source M hs rows hw hc

/-- All assumptions for the table stage, apart from the coverage of
the four finite enumerations. They do not quantify over solutions of
the circle equations or over logarithm values. -/
structure GeometryInput (B : Plan n D T Γ X I) (s : Square n a q d) where
  unit : (ZMod (remaining n q))ˣ
  valid : B.data.Valid q unit
  twist_bound : Fintype.card T ≤ 2*q
  kernel_bound : Nat.card B.data.tr.ker ≤ 2*q
  sections : B.Sections unit
  incidence : B.Incidence s

theorem relations {s : Square n a q d}
    (H : 1 < remaining n q → Nonempty (B.GeometryInput s)) : B.Relations where
  comparison hL := by
    obtain ⟨h⟩ := H hL
    exact h.incidence.comparison hL h.valid h.twist_bound h.kernel_bound
  reference hL W := by
    obtain ⟨h⟩ := H hL
    exact h.sections.reference s h.valid W

end Incidence
end BinaryCircle.Plan
