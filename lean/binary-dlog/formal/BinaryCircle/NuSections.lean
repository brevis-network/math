import BinaryCircle.NuConcrete
import BinaryCircle.Evidence
import BinaryCircle.SectionData

/-!
# From the embedded quotient to the section evidence for a finite plan

The point groups used as labels below are finite subgroups of the
geometric point group. Their finite sizes and the required orbit bounds
are obtained in NuConcrete. The chosen identification of the ambient
input field with a field model for evaluation is supplied explicitly.
Neither the identification nor the functions in the section evidence
are used to choose a discrete logarithm in the finite calculation.
-/

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinaryCircle.Weight
open BinaryHermite.Square (remaining)

variable {k J L : Type} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k} {q d n : ℕ}
  {D₀ : Elliptic.Data q d (Point J A C) J} (S : Extension L D₀ n)

abbrev Twist := T S.R.Z.π'
abbrev Quadratic := Gamma S.R.Z.π'
noncomputable abbrev Lifts := (ν S.R.Z S.onto).ker

variable {X I : Type} (u : (ZMod (remaining n q))ˣ)
  (b : Bool → S.Twist) (label : Bool → S.Quadratic → X)
  (pair : S.Twist → I → S.Quadratic × S.Quadratic)
  (mult : Bool → S.Twist → I → I → X → ℕ)
  (ts : List S.Twist) (gs : List S.Quadratic) (xs : List X) (is : List I)

noncomputable def plan : BinaryCircle.Plan n D₀ S.Twist S.Quadratic X I where
  data := circleData S.R.Z S.onto u b label pair mult
  map := S.ψ
  scalar := ts
  quadratic := gs
  projective := xs
  pair := is

variable [NeZero d] (hu : u^d=1)

include hu in
theorem plan_valid (hsq : u.val^2=(q:ZMod (remaining n q)))
    (hl : ∀ i t w, label i t=label i w ↔ w=t ∨ w=inclT S.R.Z.π' (b i)+mark S.R.Z-t)
    (hp : ∀ a i, (pair a i).1+(pair a i).2=inclT S.R.Z.π' a) :
    (S.plan u b label pair mult ts gs xs is).data.Valid q u :=
  valid S.R.Z S.onto u b label pair mult hu hsq hl hp

omit [NeZero d] in
/-- Convert an equality checked in the chosen evaluation model back
to the exact input-field element used by the executable projection. -/
theorem read_back {J' : Type} [Field J'] (e : J ≃+* J') (inc : J' →+* L)
    (hi : ∀ z, inc (e z)=algebraMap J L z) (U : D₀.twist) (y : J)
    (hy : inc (e y)=S.R.D.alpha+S.R.D.x (extendSource L D₀ U)) :
    y=D₀.alpha+D₀.x U.val := by
  rw [hi,S.horizontal] at hy
  exact (algebraMap J L).injective hy

variable [CharP k 2] [CharP L 2] [IsAlgClosed L] [Fintype X]

section Sections
variable {Z Z₁ M F F₁ F₂ A₁ : Type} [AddCommGroup Z] [AddCommGroup Z₁]
  [CommGroup M] [CommGroup A₁]
  {pt : Point L A C → Z} {pt₁ : Point L A S.R.C₁ → Z₁} {conjugate : Z₁ → Z₁}
  {div : F → Z} {div₁ : F₁ → Z₁} {ev : F → Jˣ}

include hu in
/-- Every identity depending only on the point groups and the finite
field presentation is proved here. The source functions, descent of
invariant functions, the double-cover labels, and the two restricted
section divisors and evaluations are the remaining geometric inputs. -/
theorem sections [Fintype S.Lifts] (hc : C ≠ 0) (hk : Fintype.card k=q)
    (src : Source S.R.D.π S.R.D.Q pt div ev q (Nat.card (G S.R.D.π)))
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) pt₁ conjugate div₁ S.Lifts.subtype A₁ M)
    (V : QuadraticFunctions cover F₂)
    (P : DoubleCover (S.plan u b label pair mult ts gs xs is).data S.Quadratic.subtype
      S.R.Z.π' L q)
    (inc : M → L) (hinj : Function.Injective inc)
    (raw : ∀ j a i k, SectionData V P (S.normFibre hc) inc j a i k)
    {J' : Type} [Field J'] (e : J ≃+* J') (ι : J' →+* L)
    (hι : ∀ z, ι (e z)=algebraMap J L z)
    (line : ∀ U : D₀.twist, U ≠ 0 → ∃ f,
      div f=pt (extendSource L D₀ U)+pt (-extendSource L D₀ U)-2 • pt 0 ∧
      ι (e (ev f).val)=S.R.D.alpha+S.R.D.x (extendSource L D₀ U)) :
    (S.plan u b label pair mult ts gs xs is).Sections u := by
  have hm := S.source_size hk
  apply BinaryCircle.Plan.Sections.cover hm.1 hm.2 src cover V
    (descent S.R.Z S.onto u b label pair mult hu S.trace_onto) (P.fibers pt₁)
    (extendSource L D₀) S.ψ rfl (ν_comm S.R.Z S.onto)
  · exact fun j a i k =>
      section_of_data V P (S.normFibre hc) inc hinj (S.normFibre_shift hc) j a i k
        (raw j a i k)
  · exact S.anti_source
  · exact S.lifted u b label pair mult hu hc
  · intro x hx
    obtain ⟨f,hf,he⟩ := line x hx
    exact ⟨f,hf,S.read_back e ι hι x _ he⟩

end Sections

section Geometry
variable [Fintype S.Twist] [Fintype S.Quadratic] [DecidableEq S.Quadratic] {a : ℕ}

omit [CharP k 2] [IsAlgClosed L] [NeZero d] in
theorem geometryInput (hk : Fintype.card k=q) (s : Square n a q d)
    (hv : (S.plan u b label pair mult ts gs xs is).data.Valid q u)
    (hsec : (S.plan u b label pair mult ts gs xs is).Sections u)
    (hi : (S.plan u b label pair mult ts gs xs is).Incidence s) :
    Nonempty ((S.plan u b label pair mult ts gs xs is).GeometryInput s) := by
  refine ⟨u,hv,?_,S.kernel_bound hk,hsec,hi⟩
  rw [← Nat.card_eq_fintype_card]
  exact S.twist_bound hk

end Geometry
end BinaryCircle.Nu.Extension
