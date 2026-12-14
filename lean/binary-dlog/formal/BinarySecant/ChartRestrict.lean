import BinarySecant.ChartGrid

/-!
# Restricting a geometric evaluation chart to finite point labels

The same linear map on ambient matrices serves both settings. Restriction
only pulls the three directions back along an injective homomorphism.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle Plane

variable {G Γ L : Type*} [AddCommGroup G] [AddCommGroup Γ] [Field L]
    {C : Chart G L} {j : Γ →+ G} {b A r : Γ}

/-- A chart over a subgroup containing the centre and marked point. -/
def restrict (C : Chart G L) (j : Γ →+ G) (hj : Function.Injective j)
    {b A : Γ} (hb : C.b = j b) (hA : C.A = j A) : Chart Γ L where
  b := b
  A := A
  u := fun t => C.u (j t)
  v := fun t => C.v (j t)
  h := fun t => C.h (j t)
  plus t w := by rw [C.plus,hb,hA,← map_add,← map_add,hj.eq_iff,hj.eq_iff]
  minus t w := by rw [C.minus,hb,hA,← map_add,← map_sub,hj.eq_iff,hj.eq_iff]
  middle t w := by rw [C.middle,hb,← map_add,hj.eq_iff,hj.eq_iff]

theorem Presents.restrict {F : M L →ₗ[L] M L} (H : C.Presents (j r) F)
    (hj : Function.Injective j) (hb : C.b = j b) (hA : C.A = j A) :
    (C.restrict j hj hb hA).Presents r F := by
  intro t
  obtain ⟨a,ha,he⟩ := H (j t)
  rw [← map_add,← map_sub] at he
  exact ⟨a,ha,he⟩

theorem Rational.restrict {S : AddSubgroup Γ} (H : C.Rational (S.map j))
    (hj : Function.Injective j) (hb : C.b = j b) (hA : C.A = j A) :
    (C.restrict j hj hb hA).Rational S where
  centre := by
    obtain ⟨c,hc,he⟩ := H.centre
    exact hj (he.trans hb) ▸ hc
  outside := fun h => H.outside ⟨A,h,hA.symm⟩
  odd := by
    intro x hx h
    apply H.odd (j x) ⟨x,hx,rfl⟩
    rw [← map_add,h,hb]
    rfl

theorem Rational.extend {S : AddSubgroup Γ}
    {hj : Function.Injective j} {hb : C.b = j b} {hA : C.A = j A}
    (H : (C.restrict j hj hb hA).Rational S) :
    C.Rational (S.map j) where
  centre := ⟨b,H.centre,hb.symm⟩
  outside := by
    rintro ⟨t,ht,he⟩
    exact H.outside (hj (he.trans hA) ▸ ht)
  odd := by
    rintro _ ⟨t,ht,rfl⟩ h
    exact H.odd t ht (hj (by rw [map_add,h,hb]; rfl))

variable {T I R k K : Type*} [AddCommGroup T] [CommRing R] [Field k] [Field K]
    {D : Data T Γ (Option K) I R} {q : ℕ} {ρ : K →+* L} {ι : k →+* L}
    {e : I ≃ Option k}

/-- Specialization of an evaluation on all geometric points to
the enumerated rational pencil. -/
theorem Grid.of_restrict (hj : Function.Injective j)
    (hb : C.b = j (D.ι (D.b true))) (hA : C.A = j D.A)
    (hu : ∀ t, C.u (j t) = (D.label true t).map ρ)
    (hv : ∀ t, C.v (j t) = (frob q (D.label true (D.σ t))).map ρ)
    (he : ∀ i, C.h (j (D.pair (D.b true) i).1) = (e i).map ι) :
    Grid D q (C.restrict j hj hb hA) ρ ι e := ⟨rfl,rfl,hu,hv,he⟩

end BinarySecant.Dual.Chart
