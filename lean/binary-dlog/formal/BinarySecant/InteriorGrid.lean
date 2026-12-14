import BinarySecant.Interior
import BinarySecant.DualFrames
import BinarySecant.Active
import BinarySecant.Pencil
import BinaryCircle.RankFields

/-!
# The interior criterion on the enumerated pencil

Apply the secant test to the actual rational and quadratic point
labels. The only directions used in the argument are those of the
finite pencil. Its non-double centre ensures that each of its fibres
has two different labels.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle BinaryCircle.Plane

variable {T Γ I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [Field k] [Field K] [Field L] {q : ℕ}
    {D : Data T Γ (Option K) I R} {C : Chart Γ L}

omit [Field K] in
/-- The fixed subgroup of the actual arithmetic action supplies the
rational subgroup needed by the linear algebra. -/
theorem rational_of_pencil (P : Pencil D)
    (hb : C.b = D.ι (D.b true)) (hA : C.A = D.A) : C.Rational D.ι.range where
  centre := ⟨D.b true,hb.symm⟩
  outside := by
    intro h
    have hfix := (D.fixed C.A).mpr h
    rw [hA,P.anti] at hfix
    exact P.distinct hfix.symm
  odd := by
    rintro _ ⟨x,rfl⟩ h
    exact P.odd x (D.inj (by rw [map_add,h,hb]))

omit [Field K] in
/-- The rational line of row coordinates is exhausted by the listed
pairs, with no double point. -/
theorem ruling_labels (P : Pencil D) (hb : C.b = D.ι (D.b true))
    (e : I ≃ Option k) (ι : k →+* L)
    (he : ∀ i, C.h (D.pair (D.b true) i).1 = (e i).map ι) (z : Option k) :
    ∃ t w : Γ, t ≠ w ∧ t+w=C.b ∧ C.h t = z.map ι := by
  let i := e.symm z
  refine ⟨(D.pair (D.b true) i).1,(D.pair (D.b true) i).2,?_,(P.sum _ _).trans hb.symm,?_⟩
  · simpa only [smul_zero,sub_zero] using P.pair_ne 0 i
  · rw [he,e.apply_symm_apply]

/-- A point of the curve on the conjugate diagonal must have rational
parameter. This only needs injectivity of Frobenius, not a count of
rational points. -/
theorem avoids_curve [CharP K 2] (hq : ∃ m : ℕ, q = 2^m)
    (H : C.Rational D.ι.range) (ρ : K →+* L)
    (hu : ∀ t, C.u t = (D.label true t).map ρ)
    (hv : ∀ t, C.v t = (frob q (D.label true (D.σ t))).map ρ)
    {x : Option K} (hx : x ∉ Set.range (D.z true)) (t : Γ)
    (ht : C.u t = x.map ρ) : C.v t ≠ (frob q x).map ρ := by
  intro he
  rw [hv] at he
  have h' : D.label true (D.σ t) = x :=
    Rank.sigma_injective K hq (Option.map_injective ρ.injective he)
  have hu' : C.u t = C.u (D.σ t) := ht.trans (by rw [hu,h'])
  have hf : D.σ t = t := by
    rcases (C.plus _ _).mp hu' with h|h
    · exact h.symm
    · exact (H.plus_out ⟨D.tr t,(D.tr_spec t).trans h⟩).elim
  obtain ⟨y,hy⟩ := (D.fixed t).mp hf
  apply hx
  refine ⟨y,?_⟩
  rw [Data.z,hy]
  rw [hf] at h'
  exact h'

/-- An interior column in the finite computation has a nonsingular
matrix over the coefficient field. No point outside the quadratic
label set is needed. -/
theorem grid_nonsingular [CharP K 2] [CharP k 2] [CharP L 2]
    (P : Pencil D) (W : Window (D.b true)) (hq : ∃ m : ℕ, q = 2^m)
    (hb : C.b = D.ι (D.b true)) (hA : C.A = D.A)
    (ρ : K →+* L) (ι : k →+* L) (e : I ≃ Option k)
    (hu : ∀ t, C.u t = (D.label true t).map ρ)
    (hv : ∀ t, C.v t = (frob q (D.label true (D.σ t))).map ρ)
    (he : ∀ i, C.h (D.pair (D.b true) i).1 = (e i).map ι)
    (r : Active T) {F : M L →ₗ[L] M L} (H : C.Presents (D.ι r.val) F)
    (hi : Function.Injective F) {x : Option K} (hx : x ∉ Set.range (D.z true))
    (M₀ : M k) (h : ∃ a : L, F (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix M₀) :
    qform M₀ ≠ 0 := by
  have H₀ := rational_of_pencil P hb hA
  have hr : (4:ℕ) • D.ι r.val ≠ 0 := by
    rw [← map_nsmul]
    exact fun h => W.four_ne r (D.inj (h.trans (map_zero _).symm))
  have ht : C.b-(2:ℕ)•D.ι r.val ∈ D.ι.range :=
    D.ι.range.sub_mem H₀.centre (D.ι.range.nsmul_mem ⟨r.val,rfl⟩ 2)
  exact C.nonsingular H hi hr (fun h => H₀.plus_out (h ▸ ht)) (fun h => H₀.minus_out (h ▸ ht))
    ι (ruling_labels P hb e ι he) _ _ (avoids_curve hq H₀ ρ hu hv hx) M₀ h

end BinarySecant.Dual.Chart
