import BinaryHecke.Definite
import BinaryHecke.ComplexEmbedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Reducedness from finite signed correspondences

A generator acts by integral counts N(a,b). If m(a) is the positive
stabilizer order at a, reversing the correspondence gives
m(b) N(a,b) = ε m(a) N(b,a). The scalar ε is allowed to depend on
the generator. This supplies the adjoint identity for the positive
weights 1/m(a), independently of the coefficient characteristic-zero
embedding.
-/

noncomputable section

namespace BinaryHecke.Definite

open scoped ComplexConjugate

variable {E : Type*} [Fintype E]

def weighted (w : E → ℝ) : (E → ℂ) →ₗ⋆[ℂ] (E → ℂ) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => ∑ a, (w a : ℂ) * conj (x a) * y a
      map_add' := by intro y z; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  map_add' := by
    intro x y
    ext z
    simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change (∑ a, (w a : ℂ) * conj (c * x a) * y a) = conj c * (∑ a, (w a : ℂ) * conj (x a) * y a)
    simp only [map_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem weighted_apply (w : E → ℝ) (x y : E → ℂ) :
    weighted w x y = ∑ a, (w a : ℂ) * conj (x a) * y a := rfl

theorem weighted_definite (w : E → ℝ) (hw : ∀ a, 0 < w a)
    (x : E → ℂ) (hx : weighted w x x = 0) : x=0 := by
  have hs : ∑ a, w a * Complex.normSq (x a) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← hx,weighted_apply]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,mul_assoc]
  funext a
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hw a).le (Complex.normSq_nonneg (x a)))).mp hs a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hw a).ne')

theorem weighted_adjoint (w : E → ℝ) (N : E → E → ℂ) (ε : ℂ)
    (hs : ∀ a b, (w a : ℂ) * conj (N a b) = ε * (w b : ℂ) * N b a)
    (x y u v : E → ℂ) (hu : ∀ a, u a = ∑ b, N a b * x b)
    (hv : ∀ a, v a = ∑ b, N a b * y b) :
    weighted w v x = ε * weighted w y u := by
  rw [weighted_apply,weighted_apply]
  simp only [hu,hv,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc (w a : ℂ),hs]
  ring

variable {R T I V : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup V] [Module R V] [Module T V] [IsScalarTower R T V]

/-- Apply the coefficient embedding to each coordinate of the faithful module. -/
def image (ι : R →+* ℂ) (f : V →ₗ[R] (E → R)) : V →ₛₗ[ι] (E → ℂ) where
  toFun x a := ι (f x a)
  map_add' x y := by funext a; simp
  map_smul' r x := by funext a; simp

omit [Fintype E] in
theorem image_injective (ι : R →+* ℂ) (hi : Function.Injective ι)
    (f : V →ₗ[R] (E → R)) (hf : Function.Injective f) :
    Function.Injective (image ι f) :=
  fun _ _ h => hf (funext fun a => hi (congrFun h a))

/-- A faithful action by integral, reversible counts is reduced even
when the ambient functions are restricted to a proper submodule. -/
theorem reduced_of_counts [FaithfulSMul T V]
    (ι : R →+* ℂ) (hi : Function.Injective ι)
    (f : V →ₗ[R] (E → R)) (hf : Function.Injective f)
    (v : I → T) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (m : E → ℕ) (hm : ∀ a, 0 < m a) (N : I → E → E → ℤ) (ε : I → ℤ)
    (hs : ∀ i a b, (m b : ℤ) * N i a b = ε i * (m a : ℤ) * N i b a)
    (ha : ∀ i x a, f (v i • x) a = ∑ b, (N i a b : R) * f x b) :
    IsReduced T := by
  let w := fun a => (m a : ℝ)⁻¹
  have hw (a : E) : 0 < w a := inv_pos.mpr (by exact_mod_cast hm a)
  apply reduced (image ι f) (weighted w) (image_injective ι hi f hf)
    (weighted_definite w hw) v hgen
  intro i
  have hsym (a b : E) : (w a : ℂ) * conj (N i a b : ℂ) =
      (ε i : ℂ) * (w b : ℂ) * (N i b a : ℂ) := by
    have h₁ : (m a : ℂ) ≠ 0 := by exact_mod_cast (hm a).ne'
    have h₂ : (m b : ℂ) ≠ 0 := by exact_mod_cast (hm b).ne'
    simp only [w,Complex.ofReal_inv,Complex.ofReal_natCast,map_intCast]
    field_simp
    have h : (m b : ℂ) * (N i a b : ℂ) = (ε i : ℂ) * (m a : ℂ) * (N i b a : ℂ) := by
      exact_mod_cast hs i a b
    linear_combination h
  have hact (x : V) (a : E) : image ι f (v i • x) a =
      ∑ b, (N i a b : ℂ) * image ι f x b := by
    simp [image,ha]
  exact ⟨ε i,fun x y => weighted_adjoint w (fun a b => (N i a b : ℂ)) _
    hsym _ _ _ _ (hact x) (hact y)⟩

/-- Specialization to integral p-adic coefficients. -/
theorem padic_reduced_of_counts {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] T] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] T V] [FaithfulSMul T V]
    (f : V →ₗ[ℤ_[p]] (E → ℤ_[p])) (hf : Function.Injective f)
    (v : I → T) (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (m : E → ℕ) (hm : ∀ a, 0 < m a) (N : I → E → E → ℤ) (ε : I → ℤ)
    (hs : ∀ i a b, (m b : ℤ) * N i a b = ε i * (m a : ℤ) * N i b a)
    (ha : ∀ i x a, f (v i • x) a = ∑ b, (N i a b : ℤ_[p]) * f x b) : IsReduced T := by
  obtain ⟨ι,hi⟩ := TraceLift.padic_embedding p
  exact reduced_of_counts ι hi f hf v hgen m hm N ε hs ha

end BinaryHecke.Definite
