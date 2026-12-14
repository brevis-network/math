import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The finite change of basis for a Krylov interval

We work in an arbitrary algebra, including the algebra of square matrices.
The vectors can be applied on either side: the same common denominator
clears each shifted inverse on the left and on the right.
-/
namespace Adaptive.Resolvent
open Polynomial Finset

variable {F B : Type*} [Field F] [Ring B] [Algebra F B] {m : ℕ}

noncomputable def denominator (x : Fin m → F) : F[X] :=
  ∏ j, (X-C (x j))

noncomputable def deleted (x : Fin m → F) (i : Fin m) : F[X] :=
  ∏ j ∈ univ.erase i, (X-C (x j))

theorem factor (x : Fin m → F) (i : Fin m) :
    denominator x = deleted x i * (X-C (x i)) :=
  (prod_erase_mul _ (fun j => (X-C (x j))) (mem_univ i)).symm

theorem deg_deleted (x : Fin m → F) (i : Fin m) : (deleted x i).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  exact Nat.sub_lt (Fin.pos i) (by decide)

theorem span_deleted (x : Fin m → F) (hx : Function.Injective x) (a : B) :
    Submodule.span F (Set.range fun i => aeval a (deleted x i)) =
    Submodule.span F (Set.range fun i : Fin m => a ^ (i : ℕ)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change aeval a (deleted x i) ∈ Submodule.span F (Set.range fun i : Fin m => a ^ (i : ℕ))
    rw [aeval_eq_sum_range]
    apply Submodule.sum_mem
    intro j hj
    have h : j < m := (mem_range.mp hj).trans_le (deg_deleted x i)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have deg : ((X : F[X])^(j : ℕ)).degree < (univ : Finset (Fin m)).card := by
      rw [degree_X_pow, card_univ, Fintype.card_fin]
      exact_mod_cast j.isLt
    have interp := Lagrange.eq_interpolate hx.injOn deg
    rw [Lagrange.interpolate_apply] at interp
    change a ^ (j : ℕ) ∈ Submodule.span F (Set.range fun i => aeval a (deleted x i))
    have hp : a ^ (j : ℕ) = aeval a ((X : F[X]) ^ (j : ℕ)) := by rw [map_pow, aeval_X]
    rw [hp, interp, map_sum]
    apply Submodule.sum_mem
    intro i _
    let k := ∏ l ∈ univ.erase i, (x i - x l)⁻¹
    have hb : Lagrange.basis univ x i = C k * deleted x i := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib,
        deleted, k, map_prod]
    rw [hb, map_mul, map_mul, aeval_C, aeval_C, ← Algebra.smul_def, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem shifted_span (x : Fin m → F) (hx : Function.Injective x) (a : B) (r : Fin m → B)
    (right : ∀ i, (a - algebraMap F B (x i))*r i = 1)
    (left : ∀ i, r i*(a - algebraMap F B (x i)) = 1) :
    let p := aeval a (denominator x)
    let K := Submodule.span F (Set.range fun i : Fin m => a ^ (i : ℕ))
    Submodule.span F (Set.range fun i => p*r i) = K ∧
    Submodule.span F (Set.range fun i => r i*p) = K := by
  intro p K
  have hl : (fun i => p*r i) = (fun i => aeval a (deleted x i)) := by
    funext i
    dsimp only [p]
    rw [factor x i, map_mul, map_sub, aeval_X, aeval_C, mul_assoc, right, mul_one]
  have hr : (fun i => r i*p) = (fun i => aeval a (deleted x i)) := by
    funext i
    dsimp only [p]
    rw [factor x i, mul_comm (deleted x i), map_mul, map_sub, aeval_X, aeval_C,
      ← mul_assoc, left, one_mul]
  rw [hl, hr]
  exact ⟨span_deleted x hx a, span_deleted x hx a⟩

#print axioms deg_deleted
#print axioms span_deleted
#print axioms shifted_span
end Adaptive.Resolvent
