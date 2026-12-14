import BinarySecant.ChartRestrict
import BinarySecant.FiniteDescent
import BinarySecant.DualBridge
import BinarySecant.TensorConfig

/-!
# Rational evaluation columns for all active shifts

Each translated pencil admits a single geometric linear isomorphism.
We normalize it once before descending all entries to the finite base
field. The same map on the finite chart proves nonsingularity at every
interior column and the two comparison identities.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle Plane

variable {T Γ G I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup G] [CommRing R] [Field k] [Field K] [Field L]
    {D : Data T Γ (Option K) I R} {q : ℕ} {C : Chart G L}
    {ed : Γ →+ G} {σ : G →+ G} {ρ : K →+* L} {ι : k →+* L} {e : I ≃ Option k}

/-- Simultaneous presentations in the geometric and rational fields. -/
structure Columns (D : Data T Γ (Option K) I R) (q : ℕ) (C : Chart G L)
    (ed : Γ →+ G) (ρ : K →+* L) (ι : k →+* L) where
  F : Active T → M L ≃ₗ[L] M L
  M₀ : Active T → Option K → M k
  presents : ∀ r, C.Presents (ed (D.ι r.val)) (F r).toLinearMap
  rational : ∀ r x, F r (point (x.map ρ) ((frob q x).map ρ)) = ι.mapMatrix (M₀ r x)
  invertible : ∀ r x, x ∉ Set.range (D.z true) → singular (raw (M₀ r x)) ≠ 0

namespace Columns

variable (V : Columns D q C ed ρ ι)

theorem restricted (U : Arithmetic D q C ed σ ρ) (r : Active T) :
    (C.restrict ed U.inj U.hb U.hA).Presents (D.ι r.val) (V.F r).toLinearMap :=
  (V.presents r).restrict U.inj U.hb U.hA

theorem lift (r : Active T) (x : Option K) :
    ∃ a : L, V.F r (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix (V.M₀ r x) :=
  ⟨1,by rw [one_smul,V.rational]⟩

theorem similar (r : Active T) (x : Option K) :
    BinarySecant.similar (raw (V.F r (point (x.map ρ) ((frob q x).map ρ))))
      ((raw (V.M₀ r x)).map ι) :=
  raw_similar_of_matrix ι ⟨1,one_ne_zero,by rw [one_smul,V.rational]⟩

end Columns

theorem Arithmetic.finite_columns [CharP k 2] [CharP K 2] [CharP L 2] [PerfectRing L 2]
    [Fintype k] [Fintype K] [Infinite L]
    (U : Arithmetic D q C ed σ ρ)
    (B : Grid D q (C.restrict ed U.inj U.hb U.hA) ρ ι e)
    (cfg : Tensor.Config C) (P : Pencil D) (W : Window (D.b true))
    (hq : ∃ m : ℕ, q = 2^m) (hk : Fintype.card k = q) (hK : Fintype.card K = q^2) :
    Nonempty (Columns D q C ed ρ ι) := by
  let _ : Infinite G := Tensor.infinite U
  have exists_one (r : Active T) :
      ∃ F : M L ≃ₗ[L] M L, C.Presents (ed (D.ι r.val)) F.toLinearMap ∧
      ∃ M₀ : Option K → M k, ∀ x,
        F (point (x.map ρ) ((frob q x).map ρ)) = ι.mapMatrix (M₀ x) := by
    obtain ⟨F,hF⟩ := cfg.active U W r
    exact hF.descend_finite cfg.finite σ (U.fixed_rat r.val)
      U.conjugate₁ U.conjugate₂ U.rational ρ ι hq hk hK
  choose F hF M₀ hM using exists_one
  refine ⟨⟨F,M₀,hF,hM,fun r x hx => ?_⟩⟩
  apply B.nonsingular P W hq r ((hF r).restrict U.inj U.hb U.hA) (F r).injective hx (M₀ r x)
  exact ⟨1,by rw [one_smul]; exact hM r x⟩

end BinarySecant.Dual.Chart
