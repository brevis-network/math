import BinaryCircle.BoundaryProfile
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The plane divisor from the two determinants

At each parameter point work in a power-series coordinate and arbitrary
local frames. The two determinants have effective divisors of degree
two. Their supports are detected on the special fibers. This identifies
each divisor, even if its two points coincide. The local determinant
identity then adds the multiplicities, also when the two divisors meet.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix PowerSeries

abbrev M (A : Type*) := Matrix (Fin 2) (Fin 2) A
abbrev V (A : Type*) := Fin 2 → A

variable {F Γ : Type*} [Field F]

/-- An unordered degree-two divisor retaining both points. -/
def pair (p : Γ × Γ) : Multiset Γ := {p.1,p.2}

theorem pair_swap (p : Γ × Γ) : pair p.swap = pair p :=
  Multiset.cons_swap p.2 p.1 0

@[simp] theorem pair_card (p : Γ × Γ) : (pair p).card = 2 := by simp [pair]

@[simp] theorem pair_mem (p : Γ × Γ) (t : Γ) :
    t ∈ pair p ↔ t = p.1 ∨ t = p.2 := by simp [pair]

/-- Support and total degree determine a divisor of degree two.
No distinctness condition is imposed on the labels. -/
theorem pair_eq {S : Multiset Γ} {p : Γ × Γ} (hc : S.card = 2)
    (hs : ∀ t, t ∈ S ↔ t=p.1 ∨ t=p.2) : S = pair p := by
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hc
  have h (t : Γ) : t=x ∨ t=y ↔ t=p.1 ∨ t=p.2 := by simpa using hs t
  have hh : (x=p.1 ∧ y=p.2) ∨ (x=p.2 ∧ y=p.1) := by
    have ha := h x
    have hb := h y
    have hc := h p.1
    have hd := h p.2
    grind
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact pair_swap p

/-- Specialization of a matrix in local frames. -/
def fiber (A : M (PowerSeries F)) : M F := (constantCoeff (R := F)).mapMatrix A

def nullity (A : M F) : ℕ := Module.finrank F A.mulVecLin.ker

theorem nullity_ne (A : M F) : nullity A ≠ 0 ↔ ∃ v : V F, v ≠ 0 ∧ A *ᵥ v = 0 := by
  rw [nullity, Ne, Submodule.finrank_eq_zero]
  exact (Submodule.ne_bot_iff _).trans ⟨fun ⟨v,h,h'⟩ => ⟨v,h',h⟩, fun ⟨v,h,h'⟩ => ⟨v,h',h⟩⟩

theorem det_order_ne (A : M (PowerSeries F)) :
    A.det.order ≠ 0 ↔ nullity (fiber A) ≠ 0 := by
  rw [PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, RingHom.map_det,
    nullity_ne, Matrix.exists_mulVec_eq_zero_iff]
  rfl

theorem associated_order {x y : PowerSeries F} (h : Associated x y) :
    x.order = y.order := by
  obtain ⟨a,rfl⟩ := h
  rw [order_mul, order_zero_of_unit a.isUnit, add_zero]

variable [DecidableEq Γ]

/-- Local orders are those of a nonzero section of degree two. -/
def DegreeTwo (A : Γ → M (PowerSeries F)) : Prop :=
  ∃ S : Multiset Γ, S.card = 2 ∧ ∀ t, (A t).det.order = (S.count t : ℕ∞)

variable {A B : Γ → M (PowerSeries F)} {P : Γ → PowerSeries F} {p p' : Γ × Γ}

/-- A simple test using only the constant matrices. -/
theorem DegreeTwo.orders (h : DegreeTwo A)
    (hs : ∀ t, nullity (fiber (A t)) ≠ 0 ↔ t=p.1 ∨ t=p.2) (t : Γ) :
    (A t).det.order = ((pair p).count t : ℕ∞) := by
  obtain ⟨S,hc,hS⟩ := h
  have he : S = pair p := by
    apply pair_eq hc
    intro x
    rw [← hs x, ← det_order_ne, hS, Nat.cast_ne_zero, Multiset.count_ne_zero]
  rw [hS,he]

/-- Composition of the two maps gives the plane section up to an
invertible local factor. -/
def Composition (P : Γ → PowerSeries F) (A B : Γ → M (PowerSeries F)) : Prop :=
  ∀ t, Associated (P t) ((B t * A t).det)

/-- The plane section has exactly the sum of the two line-factor
divisors. This gives orders zero through four without a case split on
how the two pairs meet. -/
theorem orders (hP : Composition P A B) (hA : DegreeTwo A) (hB : DegreeTwo B)
    (ha : ∀ t, nullity (fiber (A t)) ≠ 0 ↔ t=p.1 ∨ t=p.2)
    (hb : ∀ t, nullity (fiber (B t)) ≠ 0 ↔ t=p'.1 ∨ t=p'.2) (t : Γ) :
    (P t).order = ((pair p + pair p').count t : ℕ∞) := by
  rw [associated_order (hP t), Matrix.det_mul, order_mul, hA.orders ha, hB.orders hb,
    Multiset.count_add, Nat.cast_add, add_comm]

theorem divisor (hP : Composition P A B) (hA : DegreeTwo A) (hB : DegreeTwo B)
    (ha : ∀ t, nullity (fiber (A t)) ≠ 0 ↔ t=p.1 ∨ t=p.2)
    (hb : ∀ t, nullity (fiber (B t)) ≠ 0 ↔ t=p'.1 ∨ t=p'.2)
    (S : Multiset Γ) (hS : ∀ t, (P t).order = (S.count t : ℕ∞)) :
    S = pair p + pair p' := by
  exact Multiset.ext.mpr fun t => ENat.natCast_inj.mp ((hS t).symm.trans (orders hP hA hB ha hb t))

/-- The total section has the required zero at every jet index below
the target multiplicity. -/
theorem coeff_zero (hP : Composition P A B) (hA : DegreeTwo A) (hB : DegreeTwo B)
    (ha : ∀ t, nullity (fiber (A t)) ≠ 0 ↔ t=p.1 ∨ t=p.2)
    (hb : ∀ t, nullity (fiber (B t)) ≠ 0 ↔ t=p'.1 ∨ t=p'.2)
    (t : Γ) (n : ℕ) (hn : n < (pair p + pair p').count t) : coeff n (P t) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  rw [orders hP hA hB ha hb, ENat.natCast_lt_natCast]
  exact hn

section Labels

open Boundary

variable {T X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X I R} {W W' : Semistable T Γ} {m m' : Γ → ℕ}

omit [DecidableEq Γ] in
/-- For all four bundle profiles, the set of labels is exactly the
support of the geometric Hom dimensions. -/
theorem profile_support (h : W.Profile D m) (t : Γ) :
    m t ≠ 0 ↔ t = (W.labels D).1 ∨ t = (W.labels D).2 := by
  cases W with
  | pair x y =>
    obtain ⟨_,hx,hy,hz⟩ := h
    simp only [Semistable.labels]
    grind
  | self x split =>
    obtain ⟨hx,hz⟩ := h
    simp only [Semistable.labels]
    cases split <;> grind
  | conj x =>
    obtain ⟨_,hx,hy,hz⟩ := h
    simp only [Semistable.labels]
    grind

omit [DecidableEq Γ] in
theorem pair_matches (h : W.matches D p) : pair p = pair (W.labels D) := by
  rcases h with h|h
  · rw [h]
  · rw [h,pair_swap]

/-- The labeled statement used by a row of the finite matrix. -/
theorem profile_orders (hP : Composition P A B) (hA : DegreeTwo A) (hB : DegreeTwo B)
    (hw : W.Profile D m) (hw' : W'.Profile D m')
    (ha : ∀ t, nullity (fiber (A t)) ≠ 0 ↔ m t ≠ 0)
    (hb : ∀ t, nullity (fiber (B t)) ≠ 0 ↔ m' t ≠ 0)
    (hp : W.matches D p) (hp' : W'.matches D p') (t : Γ) :
    (P t).order = ((pair p + pair p').count t : ℕ∞) := by
  rw [pair_matches hp,pair_matches hp']
  exact orders hP hA hB (fun u => (ha u).trans (profile_support hw u))
    (fun u => (hb u).trans (profile_support hw' u)) t

end Labels

end BinaryCircle.PlaneSection
