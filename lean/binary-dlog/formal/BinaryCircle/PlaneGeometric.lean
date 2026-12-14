import BinaryCircle.PlaneEvaluation
import Mathlib.Data.Finsupp.Multiset

/-!
# Restricting the geometric determinant divisors to a finite set of points

The degree formula for a nonzero determinant section concerns all
geometric points. The finite calculation uses local frames over a
smaller field at the points of the jet cover. We pass from the former
to the latter using only change of coefficients, changes of frames,
and the absence of a kernel off the cover. In particular the geometric
formula need not assume that the determinant is nonzero in advance.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix PowerSeries Plane

variable {Γ Y K L : Type*} [Field K] [Field L]

/-- Extending the coefficient field leaves the order unchanged. -/
theorem order_map (ρ : K →+* L) (p : PowerSeries K) :
    (PowerSeries.map ρ p).order = p.order := by
  apply le_antisymm _ (le_order_map ρ)
  apply le_order
  intro i hi
  apply ρ.injective
  rw [map_zero, ← coeff_map, coeff_of_lt_order i hi]

/-- Frame changes on the source and target are independent. -/
def BaseChange (ρ : K →+* L) (f : Γ → Y)
    (A : Γ → M (PowerSeries K)) (B : Y → M (PowerSeries L)) : Prop :=
  ∀ t, ∃ U V : M (PowerSeries L), IsUnit U ∧ IsUnit V ∧
    B (f t) = U * (PowerSeries.map ρ).mapMatrix (A t) * V

variable {ρ : K →+* L} {f : Γ → Y}
  {A : Γ → M (PowerSeries K)} {B : Y → M (PowerSeries L)}

theorem BaseChange.orders (H : BaseChange ρ f A B) (t : Γ) :
    (A t).det.order = (B (f t)).det.order := by
  obtain ⟨U,V,hU,hV,h⟩ := H t
  rw [h, det_mul, det_mul, ← RingHom.map_det, order_mul, order_mul,
    order_zero_of_unit ((isUnit_iff_isUnit_det U).mp hU),
    order_zero_of_unit ((isUnit_iff_isUnit_det V).mp hV), order_map, zero_add, add_zero]

theorem BaseChange.kernel (H : BaseChange ρ f A B) (t : Γ) :
    nullity (fiber (A t)) ≠ 0 ↔ nullity (fiber (B (f t))) ≠ 0 := by
  rw [← det_order_ne, ← det_order_ne, H.orders]

/-- On a geometric curve the divisor of a nonzero determinant section
has degree equal to target bundle degree minus source bundle degree.
This is the global geometric input, written with an effective divisor. -/
def DegreeFormula (B : Y → M (PowerSeries L)) (src tgt : ℤ) : Prop :=
  (∃ y, (B y).det ≠ 0) →
    ∃ D : Y →₀ ℕ, ((D.sum (fun _ => id) : ℕ) : ℤ) = tgt - src ∧
      ∀ y, (B y).det.order = (D y : ℕ∞)

/-- A geometric fibre with a kernel must lie in the chosen finite set. -/
def Supported (f : Γ → Y) (B : Y → M (PowerSeries L)) : Prop :=
  ∀ y, nullity (fiber (B y)) ≠ 0 → y ∈ Set.range f

theorem Supported.nonzero [Finite Γ] [Infinite Y] (h : Supported f B) :
    ∃ y, (B y).det ≠ 0 := by
  obtain ⟨y,hy⟩ := (Set.finite_range f).exists_notMem
  refine ⟨y,fun he => hy (h y ((det_order_ne _).mp ?_))⟩
  rw [he,order_zero]
  exact ENat.top_ne_zero

variable {src tgt : ℤ}

theorem DegreeFormula.degree_two [DecidableEq Y] (h : DegreeFormula B src tgt)
    (hdeg : tgt - src = 2) (hn : ∃ y, (B y).det ≠ 0) : DegreeTwo B := by
  obtain ⟨D,hD,hord⟩ := h hn
  refine ⟨D.toMultiset, ?_, fun y => ?_⟩
  · rw [Finsupp.card_toMultiset]
    rw [hdeg] at hD
    exact_mod_cast hD
  · rw [Finsupp.count_toMultiset,hord]

variable [DecidableEq Γ]

/-- Restriction to any set containing the support preserves both
multiplicities, including a repeated point. -/
theorem DegreeTwo.restrict [DecidableEq Y] (h : DegreeTwo B)
    (hf : Function.Injective f) (hs : Supported f B)
    (he : ∀ t, (A t).det.order = (B (f t)).det.order) : DegreeTwo A := by
  obtain ⟨S,hc,hS⟩ := h
  have supp (y : Y) (hy : y ∈ S) : y ∈ Set.range f := by
    apply hs
    rwa [← det_order_ne,hS,Nat.cast_ne_zero,Multiset.count_ne_zero]
  obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hc
  obtain ⟨x,rfl⟩ := supp a (by simp)
  obtain ⟨y,rfl⟩ := supp b (by simp)
  refine ⟨pair (x,y),pair_card _, fun t => ?_⟩
  rw [he,hS,← Multiset.count_map_eq_count' f _ hf]
  simp [pair]

/-- The finite degree statement follows from the geometric formula,
without an a priori zero count on the finite chart. -/
theorem DegreeTwo.of_geometric [Finite Γ] [Infinite Y]
    (hf : Function.Injective f) (H : BaseChange ρ f A B)
    (hs : Supported f B) (hd : DegreeFormula B src tgt)
    (hdeg : tgt - src = 2) : DegreeTwo A := by
  classical
  exact (hd.degree_two hdeg hs.nonzero).restrict hf hs H.orders

/-- The data of the two arrows over all geometric points. Their three
bundle degrees are the ones computed from the degree-two direction
map, the filtration of the middle bundle, and the fixed flag fibres. -/
structure Geometric (ρ : K →+* L) (f : Γ → Y)
    (A₀ B₀ : Γ → M (PowerSeries K)) where
  injective : Function.Injective f
  first : Y → M (PowerSeries L)
  second : Y → M (PowerSeries L)
  first_change : BaseChange ρ f A₀ first
  second_change : BaseChange ρ f B₀ second
  first_support : Supported f first
  second_support : Supported f second
  first_formula : DegreeFormula first (-4) (-2)
  second_formula : DegreeFormula second (-2) 0

variable [Finite Γ] [Infinite Y] {A₀ B₀ : Γ → M (PowerSeries K)}

theorem Geometric.degrees (H : Geometric ρ f A₀ B₀) : DegreeTwo A₀ ∧ DegreeTwo B₀ :=
  ⟨DegreeTwo.of_geometric H.injective H.first_change H.first_support H.first_formula (by decide),
   DegreeTwo.of_geometric H.injective H.second_change H.second_support H.second_formula (by decide)⟩

open Boundary

variable {T X I R E : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R] [Field E]
  {D : Data T Γ X I R} {W : Semistable T Γ} {q : ℕ} {U : Covers Γ K}
  {v w : K × K} {m m' : Γ → ℕ}

/-- The field for generic evaluation can be different from the field
of geometric points. All jet data are still over the original field. -/
def Realization.of_geometric [CharP K 2] {σ : K →+* E} {J : Fin 2 → M E} {ι : Γ → V E}
    {x y : Γ → SeriesPair K}
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (frames : ∀ t, Frames q v w (x t) (y t) (A₀ t) (B₀ t))
    (geo : Geometric ρ f A₀ B₀)
    (source : W.Profile D m) (H : Generic A₀ (W.labels D) σ J ι)
    (hμ : ∀ t i, reduceVec ((frames t).flags i) ≠ 0)
    (hm : ∀ t, Module.finrank K (frames t).flagged = m' t) :
    Realization U (plane q v w) m m' :=
  of_evaluations hx hy frames geo.degrees.1 geo.degrees.2 source H hμ hm

end BinaryCircle.PlaneSection
