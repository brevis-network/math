import BinaryCircle.PlaneExtract
import BinaryCircle.PlaneAdjugate
import BinaryCircle.JetSeries
import Mathlib.Algebra.CharP.Algebra

/-!
# Passing the determinant divisor to the finite jet rows

A bilinear form in the four homogeneous coordinates gives an actual
power series on every local chart. Its first four coefficients are
exactly the finite rows used in the circle calculation. The local
wedge identity supplies the determinant comparison.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix Plane PowerSeries

variable {K Γ : Type*} [Field K] {q : ℕ}

abbrev SeriesPair (K : Type*) [Field K] := PowerSeries K × PowerSeries K

def homogeneous {A : Type*} (w : A × A) : V A := ![w.1,w.2]

def coordinates (x y : SeriesPair K) : Fin 2 → V (PowerSeries K) :=
  ![homogeneous x, homogeneous y]

def column (w : K × K) : V (PowerSeries K) := ![C w.1,C w.2]

/-- Columns of the two evaluations of a basis at conjugate points. -/
def columns (q : ℕ) (v w : K × K) : Fin 2 → Fin 2 → V (PowerSeries K) :=
  ![![column v, column w], ![column (bar q v),column (bar q w)]]

/-- Expand the homogeneous determinant without choosing an affine
coordinate at a point of either ruling. -/
theorem section_incidence [CharP K 2] (q : ℕ) (v w : K × K) (x y : SeriesPair K) :
    Covers.section (plane q v w) x y =
      (incidence (coordinates x y) (columns q v w)).det := by
  have : CharP (PowerSeries K) 2 :=
    charP_of_injective_ringHom (PowerSeries.C : K →+* PowerSeries K).injective 2
  simp [Covers.section,plane,incidence,det_fin_two,coordinates,columns,column,homogeneous,
    wedge,bar,CharTwo.sub_eq_add]
  ring

/-- Local identities for the two arrows in compatible frames. -/
structure Frames (q : ℕ) (v w : K × K) (x y : SeriesPair K)
    (A B : M (PowerSeries K)) where
  eval : Fin 2 → M (PowerSeries K)
  maps : Fin 2 → Fin 2 → M (PowerSeries K)
  flags : Fin 2 → V (PowerSeries K)
  rows : Fin 2 → (PowerSeries K)ˣ
  cols : Fin 2 → (PowerSeries K)ˣ
  first : ∀ i j, eval i *ᵥ A.col j = (maps i j).adjugate *ᵥ coordinates x y i
  second : ∀ i (u : V (PowerSeries K)), (B *ᵥ u) i = wedge (eval i *ᵥ u) (flags i)
  fixed : ∀ i j, maps i j *ᵥ flags i =
    ((rows i).val * (cols j).val) • columns q v w i j

theorem Frames.associated [CharP K 2] {v w : K × K} {x y : SeriesPair K}
    {A B : M (PowerSeries K)} (H : Frames q v w x y A B) :
    Associated (Covers.section (plane q v w) x y) (B*A).det := by
  rw [section_incidence]
  exact incidence_associated A B _ H.flags H.maps H.eval _ H.rows H.cols H.first H.second H.fixed

variable [DecidableEq Γ]

/-- Data comparing a candidate plane with the two degree-two determinant
sections, indexed by the same points as the jet cover. -/
structure Realization (U : Covers Γ K) (B : Raw K) (m m' : Γ → ℕ) where
  left : Γ → SeriesPair K
  right : Γ → SeriesPair K
  first : Γ → M (PowerSeries K)
  second : Γ → M (PowerSeries K)
  left_coord : ∀ t, (U.left.jet t).Coord (left t)
  right_coord : ∀ t, (U.right.jet t).Coord (right t)
  composition : Composition (fun t => Covers.section B (left t) (right t)) first second
  degree₁ : DegreeTwo first
  degree₂ : DegreeTwo second
  ker₁ : ∀ t, nullity (fiber (first t)) ≠ 0 ↔ m t ≠ 0
  ker₂ : ∀ t, nullity (fiber (second t)) ≠ 0 ↔ m' t ≠ 0

namespace Realization

variable {U : Covers Γ K} {B : Raw K} {m m' : Γ → ℕ}

/-- Frames and a generic-point classification produce the required
local comparison, without an assumption on any jet row. -/
def of_frames [CharP K 2] {L : Type*} [Field L] {v w : K × K}
    {p : Γ × Γ} {J : V K → M L} {ι : Γ → V L}
    {x y : Γ → SeriesPair K} {A B : Γ → M (PowerSeries K)}
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (frames : ∀ t, Frames q v w (x t) (y t) (A t) (B t))
    (hA : DegreeTwo A) (hB : DegreeTwo B)
    (H : First A p J ι) (hm : ∀ t, m t ≠ 0 ↔ t=p.1 ∨ t=p.2)
    (hb : ∀ t, nullity (fiber (B t)) = m' t) :
    Realization U (plane q v w) m m' where
  left := x
  right := y
  first := A
  second := B
  left_coord := hx
  right_coord := hy
  composition t := (frames t).associated
  degree₁ := hA
  degree₂ := hB
  ker₁ t := (H.support t).trans (hm t).symm
  ker₂ t := by rw [hb]

variable (H : Realization U B m m')

include H in
/-- The resulting geometric plane cannot have all four coefficients
zero. This follows from finiteness of the two divisor degrees. -/
theorem nonzero : B.Nonzero := by
  obtain ⟨S,hcard,h₁⟩ := H.degree₁
  obtain ⟨t,u,rfl⟩ := Multiset.card_eq_two.mp hcard
  obtain ⟨T,_,h₂⟩ := H.degree₂
  by_contra hz
  simp only [Raw.Nonzero, not_or, not_not] at hz
  have h₀ : Covers.section B (H.left t) (H.right t) = 0 := by
    simp [Covers.section,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  have h := associated_order (H.composition t)
  dsimp only at h
  rw [h₀,order_zero,det_mul,order_mul,h₁,h₂,← Nat.cast_add] at h
  exact ENat.natCast_ne_top _ h.symm

open Boundary

variable {T X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X I R} {W W' : Semistable T Γ} {p p' : Γ × Γ}

include H in
theorem vanishes (hw : W.Profile D m) (hw' : W'.Profile D m')
    (hp : W.matches D p) (hp' : W'.matches D p') :
    U.Vanishes B (pair p + pair p') := by
  intro t n hn
  have hlt := hn.trans_le (Multiset.count_le_card _ _)
  rw [Multiset.card_add,pair_card,pair_card] at hlt
  rw [← U.coeff_section B t (H.left_coord t) (H.right_coord t) hlt]
  apply coeff_of_lt_order
  have h₀ := profile_orders H.composition H.degree₁ H.degree₂ hw hw' H.ker₁ H.ker₂ hp hp' t
  exact lt_of_lt_of_eq (ENat.natCast_lt_natCast.mpr hn) h₀.symm

end Realization


open Boundary

variable {U : Covers Γ K} {B : Raw K} {m m' : Γ → ℕ}
  {T X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X I R} {W W' : Semistable T Γ} {p p' : Γ × Γ}

theorem profile_vanishes (H : Realization U B m m')
    (hw : W.Profile D m) (hw' : W'.Profile D m')
    (hp : W.matches D p) (hp' : W'.matches D p') :
    U.Vanishes B (four p.1 p.2 p'.1 p'.2) := by
  rw [four_eq]
  exact H.vanishes hw hw' hp hp'

/-- The three-row cofactor computation yields exactly the multiplicities
of the geometric plane. The fourth divisor point enters through the
local order proof. -/
theorem profile_mult [DecidableEq K] (q : ℕ) (H : Realization U B m m')
    (hw : W.Profile D m) (hw' : W'.Profile D m')
    (hp : W.matches D p) (hp' : W'.matches D p') :
    (U.through p.1 p.2 p'.1).mult q = B.mult q := by
  funext x
  exact U.through_mult _ _ _ _ H.nonzero (profile_vanishes H hw hw' hp hp') x

theorem normalized_mult [DecidableEq K] [CharP K 2] [Fintype K]
    (H : Realization U B m m') (hw : W.Profile D m) (hw' : W'.Profile D m')
    (hp : W.matches D p) (hp' : W'.matches D p')
    (hq : ∃ k, q=2^k) (hK : Fintype.card K = q^2)
    (hc : (U.through p.1 p.2 p'.1).Compatible q) :
    (U.normalized p.1 p.2 p'.1 hq hK hc).mult = B.mult q := by
  funext x
  exact U.normalized_mult _ _ _ _ hq hK hc H.nonzero (profile_vanishes H hw hw' hp hp') x

end BinaryCircle.PlaneSection
