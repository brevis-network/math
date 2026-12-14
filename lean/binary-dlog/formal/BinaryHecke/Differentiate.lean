import BinaryHecke.Cocycle
import BinaryHecke.Derivations

/-!
# Differentiating a fixed-determinant representation

The scalar-valued derivation is applied entry by entry. It annihilates
the coefficient ring, so fixed determinants give trace-zero cocycles.
-/

namespace BinaryHecke.Differentiate

open BinaryHecke.Cocycle

variable {R T A G : Type*} [CommRing R] [CommRing T] [CommRing A] [Group G]
    [Algebra R T] [Algebra R A]

def matrix (ρ : G →* (M T)ˣ) (δ : T →ₗ[R] A) (g : G) : M A := (ρ g).val.map δ

theorem trace (ρ : G →* (M T)ˣ) (δ : T →ₗ[R] A) (g : G) :
    dtrace (matrix ρ δ) g = δ (ρ g).val.trace := by
  rw [dtrace,matrix,Matrix.trace_fin_two,Matrix.trace_fin_two,map_add]
  rfl

theorem weighted (ρ : G →* (M T)ˣ) (δ : T →ₗ[R] A) (g : G)
    (w : R) (v : T) (ht : (ρ g).val.trace = algebraMap R T w * v) :
    dtrace (matrix ρ δ) g = w • δ v := by
  rw [trace,ht,← Algebra.smul_def,map_smul]

variable {ψ : T →ₐ[R] A} {δ : T →ₗ[R] A} {ρ : G →* (M T)ˣ} {ρ₀ : G →* (M A)ˣ}

omit [Group G] in
theorem kills_base (hd : Duality.IsDerivation ψ δ) (r : R) :
    δ (algebraMap R T r) = 0 := by
  rw [← mul_one (algebraMap R T r),← Algebra.smul_def,map_smul,hd.map_one_eq_zero,smul_zero]

omit [Group G] in
theorem product (hd : Duality.IsDerivation ψ δ) (X Y : M T) :
    (X*Y).map δ = X.map δ * Y.map ψ + X.map ψ * Y.map δ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,map_add,
    Matrix.add_apply,hd _ _]
  ring

omit [Group G] in
theorem determinant (hd : Duality.IsDerivation ψ δ) (X : M T) :
    ddet (X.map ψ) (X.map δ) = δ X.det := by
  simp only [ddet,Matrix.map_apply,Matrix.det_fin_two,map_sub,hd _ _]
  ring

/-- The entrywise derivative of a lift satisfies the matrix product
rule and the fixed-determinant relation at the specialized representation. -/
theorem derivative (hd : Duality.IsDerivation ψ δ)
    (hs : ∀ g, (ρ g).val.map ψ = (ρ₀ g).val)
    (hdet : ∀ g, ∃ r : R, (ρ g).val.det = algebraMap R T r) :
    Deriv ρ₀ (matrix ρ δ) := by
  constructor
  · intro g h
    rw [matrix,map_mul,Units.val_mul,product hd,hs,hs,matrix,matrix]
  · intro g
    obtain ⟨r,hr⟩ := hdet g
    rw [← hs,matrix,determinant hd,hr,kills_base hd]

end BinaryHecke.Differentiate
