import BinaryHecke.LocalWhittaker
import BinaryHecke.SparseRows
import Mathlib.RingTheory.Trace.Basic

/-!
# The first Whittaker coefficient in the finite matrices

The degree-zero extension space is one-dimensional. Rescaling an
endpoint identifies all nonzero extensions as flagged bundles. Their
total character sum is minus one. Thus only the split and nonsplit
columns occur in the normalization row. We use the inverse of q as a
ring element, so this works over a composite coefficient ring.
-/

namespace BinaryHecke.Whittaker

open Fourier Matrix Sparse

variable {k R A X : Type*} [Field k] [CommRing R] [CommRing A]
  [AddCommGroup X] [Module k X] [Fintype X]

/-- The unnormalized character sum is the split value minus the
common nonsplit value. -/
theorem split_sum {ψ : k → R} (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (e : X ≃ₗ[k] k) (f : X → R) {a b : R} (hs : f 0 = a)
    (hn : ∀ x, x ≠ 0 → f x = b) :
    ∑ x, ψ (e x) * f x = a - b := by
  have hker : ¬LinearMap.ker (0 : X →ₗ[k] X) ≤ LinearMap.ker e.toLinearMap := by
    intro h
    have he := h (show e.symm 1 ∈ LinearMap.ker (0 : X →ₗ[k] X) from LinearMap.mem_ker.mpr rfl)
    have he' : e (e.symm 1) = 0 := LinearMap.mem_ker.mp he
    rw [e.apply_symm_apply] at he'
    exact one_ne_zero he'
  have hz : ∑ x, ψ (e x) * b = 0 :=
    vanishing_aligned h₂ hψ 0 e.toLinearMap hker (fun _ => b)
  calc
    _ = ∑ x, (ψ (e x) * f x - ψ (e x) * b) := by rw [Finset.sum_sub_distrib,hz,sub_zero]
    _ = _ := by
      rw [Fintype.sum_eq_single 0]
      · rw [map_zero,hψ.zero,hs,one_mul,one_mul]
      · intro x hx
        rw [hn x hx,sub_self]

section Row

variable {F : Type*} [DecidableEq F]

/-- Normalization row in the finite system, where r is q⁻¹. -/
def firstRow (s n : F) (r : R) : F → R :=
  weightedRow [(some s,r),(some n,-r)]

/-- Applying the row uses exactly two entries of the support vector. -/
theorem firstRow_apply [Fintype F] (s n : F) (r : R) (v : F → R) :
    firstRow s n r ⬝ᵥ v = r * (v s - v n) := by
  rw [firstRow,weightedRow_apply,mul_sub]
  simp [sub_eq_add_neg]

/-- Entrywise reduction of the row agrees with constructing it in the
target ring. -/
theorem firstRow_map (s n : F) (r : R) (ρ : R →+* A) :
    ρ ∘ firstRow s n r = firstRow s n (ρ r) := by
  rw [firstRow,weightedRow_map]
  simp [firstRow]

variable [Fintype F] [Fintype k]

/-- The row computes the normalized degree-zero coefficient. The
normalization is characterized by multiplication by the cardinality
of the extension space. -/
theorem firstRow_value {ψ : k → R} (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (e : X ≃ₗ[k] k) (s n : F) (v : F → R) {r m : R}
    (hr : r * (Fintype.card k:R) = 1)
    (f : X → R) (hs : f 0 = v s) (hn : ∀ x, x ≠ 0 → f x = v n)
    (havg : ∑ x, ψ (e x) * f x = (Fintype.card X:R) * m) :
    firstRow s n r ⬝ᵥ v = m := by
  rw [firstRow_apply,← split_sum h₂ hψ e f hs hn,havg,
    Fintype.card_congr e.toEquiv,← mul_assoc,hr,one_mul]

variable {Ω Ψ I : Type*} [DecidableEq Ω]

/-- The coefficient field of the support frame assembled from
neighbor lists has the required value, independently of those lists. -/
theorem firstRow_frame {ψ : k → R} (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (e : X ≃ₗ[k] k) (s n : F) (v : F → R) {r m : R}
    (hr : r * (Fintype.card k:R) = 1)
    (f : X → R) (hs : f 0 = v s) (hn : ∀ x, x ≠ 0 → f x = v n)
    (havg : ∑ x, ψ (e x) * f x = (Fintype.card X:R) * m)
    (ι : F ↪ Ω) (signEdges : Ψ → List (Option F × R))
    (opEdges : I → Ω → List (Option F × R)) (eig : I → R) :
    (System.ofNeighbors ι signEdges opEdges (firstRow s n r) eig).frame.coeff v = m :=
  firstRow_value h₂ hψ e s n v hr f hs hn havg

end Row

/-- On a one-dimensional extension space the nonzero canonical
section gives an identification with the ground field. -/
theorem phase_bijective [Fintype k] (α : X →ₗ[k] k) (ha : ∃ x, α x ≠ 0)
    (hd : Module.finrank k X = 1) : Function.Bijective α := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · obtain ⟨x,hx⟩ := ha
    intro u
    exact ⟨(u / α x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩
  · rw [Module.card_eq_pow_finrank (K:=k),hd,pow_one]

omit [CommRing R] [Fintype X] in
/-- Nonzero extensions in a one-dimensional space differ by
rescaling, so invariance under rescaling gives the common value needed
in the nonsplit column. -/
theorem nonsplit_value (e : X ≃ₗ[k] k) (f : X → R)
    (hf : ∀ (a : k), a ≠ 0 → ∀ x, f (a • x) = f x)
    (x : X) (hx : x ≠ 0) : f x = f (e.symm 1) := by
  have hu : e x ≠ 0 := by rwa [map_ne_zero_iff e e.injective]
  have he : e x • e.symm 1 = x := by
    apply e.injective
    rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
  exact he ▸ hf (e x) hu (e.symm 1)

end BinaryHecke.Whittaker

namespace BinaryHecke.Fourier

variable {k R A : Type*} [Field k] [Fintype k] [CharP k 2] [CommRing R] [CommRing A]

local instance : Algebra (ZMod 2) k := (ZMod.castHom (dvd_refl 2) k).toAlgebra

/-- The trace character over a finite field of characteristic two. -/
noncomputable def traceSign (R : Type*) [CommRing R] (x : k) : R :=
  if Algebra.trace (ZMod 2) k x = 0 then 1 else -1

/-- Trace is surjective even in even extension degree. -/
theorem sign_trace (k R : Type*) [Field k] [Fintype k] [CharP k 2] [CommRing R] :
    Sign (traceSign (k:=k) R) := by
  constructor
  · simp [traceSign]
  · intro u v
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases two (Algebra.trace (ZMod 2) k u) with hu|hu <;>
      rcases two (Algebra.trace (ZMod 2) k v) with hv|hv <;>
        simp [traceSign,map_add,hu,hv,CharTwo.add_self_eq_zero]
  · obtain ⟨x,hx⟩ := Algebra.trace_surjective (ZMod 2) k 1
    exact ⟨x,by simp [traceSign,hx]⟩

omit [Fintype k] in
/-- The trace signs are compatible with all changes of coefficient ring. -/
theorem map_traceSign (ρ : R →+* A) (x : k) :
    ρ (traceSign R x) = traceSign A x := by
  unfold traceSign
  split <;> simp

end BinaryHecke.Fourier
