import BinarySecant.MatchGraph
import BinarySecant.Grid

/-!
# Intersections of the interior projective graphs

The mixed count is the baseline at the determinant polarization plus
one copy of the field size if the two forms are proportional. These
identities include infinity and hold over the coefficient ring used
for the higher-precision Gram calculation.
-/

namespace BinarySecant.Match

open BinaryCircle.Plane

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
variable {S : Type*} [Semiring S]

theorem perm_iff {F : Raw K} (hF : singular F ≠ 0) (x y : Option K) :
    F.eval x y = 0 ↔ perm F hF x = y :=
  (graph hF x y).trans eq_comm

theorem exists_perm (F : Raw K) (hF : singular F ≠ 0) :
    ∃ σ : Equiv.Perm (Option K), ∀ x y, F.eval x y = 0 ↔ σ x = y :=
  ⟨perm F hF,perm_iff hF⟩

theorem plot_eq (R : Type*) [CommRing R] {F : Raw K} (hF : singular F ≠ 0)
    (a : Option K × Option K) :
    plot R (perm F hF) a = if F.eval a.1 a.2 = 0 then 1 else 0 := by
  simp only [plot,bit,perm_iff hF]

variable [Fintype K]

theorem row {F : Raw K} (hF : singular F ≠ 0) (G : Raw K) (x : Option K) :
    (∑ y : Option K, (if F.eval x y = 0 then (1:S) else 0) *
      (if G.eval x y = 0 then 1 else 0)) =
    if quad (lead F G) (polar F G) (last F G) x = 0 then 1 else 0 := by
  simp only [graph hF, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ (value F x)]
  simp only [Finset.mem_univ,if_true,second hF G x]

theorem count (F G : Raw K) (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    [Decidable (similar F G)] :
    (∑ x : Option K, ∑ y : Option K, (if F.eval x y = 0 then (1:S) else 0) *
      (if G.eval x y = 0 then 1 else 0)) =
    baseline S (polar F G) (singular F * singular G) +
      if similar F G then (Fintype.card K:S) else 0 := by
  have h : lead F G = 0 ∧ polar F G = 0 ∧ last F G = 0 ↔ similar F G :=
    ⟨fun ⟨a,b,c⟩ => similar_of_singular hF hG a b c, singular_of_similar⟩
  simp only [row hF,quad_count (determinant F G),h]

variable {R : Type*} [CommRing R]

theorem plot_count (F G : Raw K) (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    [Decidable (similar F G)] :
    (∑ a : Option K × Option K, plot R (perm F hF) a * plot R (perm G hG) a) =
    baseline R (polar F G) (singular F * singular G) +
      if similar F G then (Fintype.card K:R) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [plot_eq]
  exact count F G hF hG

/-- The same formula with the two projectivities supplied separately. -/
theorem plot_count_of (F G : Raw K) (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    [Decidable (similar F G)] {f g : Equiv.Perm (Option K)}
    (hf : ∀ x y, F.eval x y = 0 ↔ f x = y) (hg : ∀ x y, G.eval x y = 0 ↔ g x = y) :
    (∑ a : Option K × Option K, plot R f a * plot R g a) =
    baseline R (polar F G) (singular F * singular G) +
      if similar F G then (Fintype.card K:R) else 0 := by
  rw [Fintype.sum_prod_type,← count F G hF hG]
  simp only [hf,hg,plot,bit]

end BinarySecant.Match

