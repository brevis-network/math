import BinarySecant.DualBridge
import BinarySecant.ChartRestrict

/-!
# The two comparison fields of a finite quadric

The geometric chart is first restricted to the actual quadratic point
labels. The matrices may use independent projective representatives.
-/

namespace BinarySecant.Dual.Chart.Grid

open BinaryCircle BinaryCircle.Plane

variable {T Γ I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [Field k] [Field K] [Field L] [CharP L 2]
    {D : Data T Γ (Option K) I R} {q : ℕ} {C : Chart Γ L}
    {ρ : K →+* L} {ι : k →+* L} {e : I ≃ Option k}
    {F : Active T → M L →ₗ[L] M L} {A : Active T → Option K → Raw k}

theorem compare_at (B : Grid D q C ρ ι e) (P : Pencil D) (W : Window (D.b true))
    (marked : D.A + D.A ∉ D.ι.range)
    (lift : ∀ r, C.Presents (D.ι r.val) (F r))
    (rep : ∀ r x, similar (raw (F r (point (x.map ρ) ((frob q x).map ρ)))) ((A r x).map ι))
    (r s : Active T) (hrs : r ≠ s) (x y : Option K) :
    (polar (A r x) (A s y) = 0 ↔ polar (A s x) (A r y) = 0) ∧
    singular (A r x) * singular (A s y) * (polar (A s x) (A r y))^2 =
      singular (A s x) * singular (A r y) * (polar (A r x) (A s y))^2 := by
  refine (B.rational P).compare (by rw [B.hA]; exact marked) (lift r) (lift s)
    ⟨r.val,rfl⟩ ⟨s.val,rfl⟩ ?_ ?_ ?_ ?_ ι
    (rep r x) (rep s y) (rep s x) (rep r y)
  · rw [B.hb]
    exact fun h => W.ne_z r (D.inj h)
  · rw [← map_add,← two_nsmul]
    exact fun h => W.two_ne r (D.inj (h.trans (map_zero _).symm))
  · rw [← map_add,← map_add,← two_nsmul,← two_nsmul]
    exact fun h => W.double_ne r s hrs (D.inj h)
  · obtain ⟨a,ha⟩ := r.is_double
    obtain ⟨b,hb⟩ := s.is_double
    refine ⟨D.ι (a+b),⟨a+b,rfl⟩,?_⟩
    rw [← map_add,← map_add,← two_nsmul,nsmul_add,ha,hb]

theorem compare (B : Grid D q C ρ ι e) (P : Pencil D) (W : Window (D.b true))
    (marked : D.A + D.A ∉ D.ι.range)
    (lift : ∀ r, C.Presents (D.ι r.val) (F r))
    (rep : ∀ r x, similar (raw (F r (point (x.map ρ) ((frob q x).map ρ)))) ((A r x).map ι)) :
    (∀ r s : Active T, r ≠ s → r ≠ -s → ∀ x y,
      polar (A r x) (A s y) = 0 ↔ polar (A s x) (A r y) = 0) ∧
    (∀ r s : Active T, r ≠ s → r ≠ -s → ∀ x y,
      singular (A r x) * singular (A s y) * (polar (A s x) (A r y))^2 =
        singular (A s x) * singular (A r y) * (polar (A r x) (A s y))^2) :=
  ⟨fun r s hrs _ x y => (B.compare_at P W marked lift rep r s hrs x y).1,
   fun r s hrs _ x y => (B.compare_at P W marked lift rep r s hrs x y).2⟩

theorem compare_matrices (B : Grid D q C ρ ι e) (P : Pencil D) (W : Window (D.b true))
    (marked : D.A + D.A ∉ D.ι.range)
    (lift : ∀ r, C.Presents (D.ι r.val) (F r))
    (mat : Active T → Option K → M k)
    (rep : ∀ r x, ∃ a : L, a ≠ 0 ∧
      F r (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix (mat r x)) :
    let A := fun r x => raw (mat r x)
    (∀ r s : Active T, r ≠ s → r ≠ -s → ∀ x y,
      polar (A r x) (A s y) = 0 ↔ polar (A s x) (A r y) = 0) ∧
    (∀ r s : Active T, r ≠ s → r ≠ -s → ∀ x y,
      singular (A r x) * singular (A s y) * (polar (A s x) (A r y))^2 =
        singular (A s x) * singular (A r y) * (polar (A r x) (A s y))^2) :=
  B.compare P W marked lift (A:=fun r x => raw (mat r x))
    (fun r x => raw_similar_of_matrix ι (rep r x))

end BinarySecant.Dual.Chart.Grid

