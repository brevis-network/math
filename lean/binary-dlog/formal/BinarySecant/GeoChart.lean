import BinarySecant.Geo
import BinarySecant.Dual
import BinaryCircle.RankFields

/-!
# The geometric comparison in quadric coordinates

An arithmetic chart extends the enumerated first coordinate to all
geometric points. The two external pencils are conjugate and the
middle one is rational. Under these conditions the two-ruling test
can be expressed using only the first projection.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle BinaryCircle.Plane

variable {T Γ G I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup G] [CommRing R] [Field k] [Field K] [Field L]

/-- Geometric and finite coordinate compatibility. The middle projection
is recorded as well, for the descent to the finite grid. -/
structure Arithmetic (D : Data T Γ (Option K) I R) (q : ℕ) (C : Chart G L)
    (ed : Γ →+ G) (σ : G →+ G) (ρ : K →+* L) : Prop where
  inj : Function.Injective ed
  comm : ∀ t, ed (D.σ t) = σ (ed t)
  fixed : ∀ t, σ (σ t) = t → ∃ u, ed u = t
  hb : C.b = ed (D.ι (D.b true))
  hA : C.A = ed D.A
  hu : ∀ t, C.u (ed t) = (D.label true t).map ρ
  conjugate₁ : ∀ t, C.u (σ t) = frob q (C.v t)
  conjugate₂ : ∀ t, C.v (σ t) = frob q (C.u t)
  rational : ∀ t, C.h (σ t) = frob q (C.h t)
  onto : Function.Surjective C.u

/-- The first coordinate and the quadratic Frobenius action used by
the four-point support test. -/
def pencil (C : Chart G L) (σ : G →+ G) (hi : Function.Injective σ)
    (hb : σ C.b = C.b) (ha : σ C.A = -C.A) : Geo.Pencil G (Option L) :=
  ⟨σ,C.b,C.A,C.u,hi,hb,ha,C.plus⟩

namespace Arithmetic

variable {D : Data T Γ (Option K) I R} {C : Chart G L} {q : ℕ}
    {ed : Γ →+ G} {σ : G →+ G} {ρ : K →+* L}
    (U : Arithmetic D q C ed σ ρ)

include U

theorem fixed_b : σ C.b = C.b := by
  rw [U.hb,← U.comm,Pencil.fixed]

theorem anti (P : Pencil D) : σ C.A = -C.A := by
  rw [U.hA,← U.comm,P.anti,map_neg]

theorem distinct (P : Pencil D) : C.A ≠ -C.A := by
  rw [U.hA,← map_neg]
  exact fun he => P.distinct (U.inj he)

theorem fixed_rat (t : T) : σ (ed (D.ι t)) = ed (D.ι t) := by
  rw [← U.comm,Pencil.fixed]

theorem hv (t : Γ) : C.v (ed t) = (frob q (D.label true (D.σ t))).map ρ := by
  have h := U.conjugate₂ (ed (D.σ t))
  rw [← U.comm,D.invol,U.hu,frob_map] at h
  exact h

variable [CharP L 2]

/-- The first two coordinates separate geometric points, hence the
conjugation on points is injective. -/
theorem sigma_inj (P : Pencil D) (hq : ∃ m : ℕ, q = 2^m) :
    Function.Injective σ := by
  intro t w he
  have h₁ := congrArg C.u he
  have h₂ := congrArg C.v he
  rw [U.conjugate₁,U.conjugate₁] at h₁
  rw [U.conjugate₂,U.conjugate₂] at h₂
  have hv := (C.minus _ _).mp (Rank.sigma_injective L hq h₁)
  have hu := (C.plus _ _).mp (Rank.sigma_injective L hq h₂)
  by_contra h
  have hn := (hu.resolve_left h).symm.trans (hv.resolve_left h)
  rw [sub_eq_add_neg] at hn
  exact U.distinct P (add_left_cancel hn)

variable [Fintype K]

omit U [CharP L 2] in
theorem frob_twice (hK : Fintype.card K = q^2) (ρ : K →+* L) (x : Option K) :
    frob q (frob q (x.map ρ)) = x.map ρ := by
  rw [frob_map,frob_map]
  cases x <;> simp only [frob,Option.map_none,Option.map_some,pow_twice hK]

/-- The finite realization uses only ordinary field inclusion on the
horizontal coordinate and the given embedding on the point group. -/
def realization (P : Pencil D) (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2) :
    Geo.Realization D (C.pencil σ (U.sigma_inj P hq) U.fixed_b (U.anti P)) where
  ed := ed
  inj := U.inj
  comm := U.comm
  centre := U.hb.symm
  fixed := U.fixed
  label := Option.map ρ
  label_inj := Option.map_injective ρ.injective
  read := fun t => (U.hu t).symm
  rational := by
    intro x
    refine ⟨U.onto _,?_⟩
    intro t ht
    change C.u t = x.map ρ at ht
    change C.u (σ (σ t)) = x.map ρ
    rw [U.conjugate₁,U.conjugate₂,ht,frob_twice hK]

theorem ruling_right (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2)
    {r : G} (hr : σ r = r) (t : G) (x : Option K) :
    C.v (C.b-t-r) = (frob q x).map ρ ↔ C.u (C.b-σ t-r) = x.map ρ := by
  have hinj : Function.Injective (frob (K:=L) q) := Rank.sigma_injective L hq
  rw [← hinj.eq_iff,← U.conjugate₁,map_sub,map_sub,U.fixed_b,hr,
    ← frob_map,frob_twice hK]

/-- A direct interface for the unscaled geometric matrix or any of
its known nonzero multiples. -/
theorem detects (P : Pencil D) (hq : ∃ m : ℕ, q = 2^m) (hK : Fintype.card K = q^2)
    {r : G} (hr : σ r = r) {x : Option K} {F : Raw L}
    (hf : ∀ t, F.eval (C.h t) (C.h (t-C.A)) = 0 ↔
      C.u (t-r) = x.map ρ ∨ C.v (C.b-t-r) = (frob q x).map ρ) :
    (C.pencil σ (U.sigma_inj P hq) U.fixed_b (U.anti P)).Detects C.h r (x.map ρ) F := by
  intro t
  change F.eval (C.h t) (C.h (t-C.A)) = 0 ↔
    C.u (t-r) = x.map ρ ∨ C.u (C.b-σ t-r) = x.map ρ
  rw [hf,U.ruling_right hq hK hr]

end Arithmetic
end BinarySecant.Dual.Chart

