import BinaryHecke.Cocycle
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The residual Galois upper bound from a dihedral quotient

This file proves the group-theoretic part of the dimension bound. The
arithmetic inputs are explicit. `tame` states the Frobenius relation on
additive characters at one inertia generator and `unramified` states
degree factorization after all its conjugates are killed. A function
into a discrete coefficient field is continuous exactly when it is
locally constant.

There is no assumption of a linear choice of lifts of eigenvalue
derivatives to matrix-valued deformations.
-/

namespace BinaryHecke.GaloisBound

open Cocycle

variable {G Q K : Type*} [Group G] [Group Q] [Field K]

/-- Additive on the kernel. The values outside the kernel are unrestricted. -/
def AddOn {A : Type*} [AddMonoid A] (π : G →* Q) (b : G → A) : Prop :=
  ∀ g t : G, π g = 1 → π t = 1 → b (g*t) = b g + b t

/-- Group and geometric inputs. The two matrices suffice to rule out all
invariants in the trace-zero adjoint representation. The chosen Frobenius
has diagonal entries q and q⁻¹ in the residual field. -/
structure Hyp [TopologicalSpace G] [Fintype Q] (π : G →* Q)
    (ρ : G →* (M K)ˣ) (q : Kˣ) (f s z : G) (degree : G → K) : Prop where
  onto : Function.Surjective π
  order : (Fintype.card Q : K) ≠ 0
  trivial : ∀ g, π g = 1 → ρ g = 1
  inertia : π z = 1
  frob : (ρ f).val = diag q
  exchange : (ρ s).val = swap K
  four : q.val ^ 4 ≠ 1
  two : (2:K) ≠ 0
  degree_conj : ∀ g t, π t = 1 → degree (g*t*g⁻¹) = degree t
  tame : ∀ b : G → K, IsLocallyConstant b → AddOn π b →
    b (f*z*f⁻¹) = q.val ^ 2 * b z
  unramified : ∀ b : G → K, IsLocallyConstant b → AddOn π b →
    (∀ g, b (g*z*g⁻¹) = 0) → ∃ a : K, ∀ t, π t = 1 → b t = a * degree t

section Matrices

variable {ρ : G →* (M K)ˣ} {q : Kˣ} {f s : G} {A : M K}

private theorem fixed_scalar_zero {x t : K} (hne : t ≠ 1) (he : x = t*x) : x = 0 := by
  have hz : (t-1)*x = 0 := by rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem square_ne_one (hq : q.val^4 ≠ 1) : q.val^2 ≠ 1 := by
  intro he
  apply hq
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, he, one_pow]

/-- Commute through a diagonal matrix without inverting a general matrix. -/
private theorem diagonal_relation (hf : (ρ f).val = diag q)
    {t : K} (he : act ρ f A = t • A) :
    A 0 0 = t * A 0 0 ∧
    A 1 1 = t * A 1 1 ∧
    A 1 0 = (t * q.val^2) * A 1 0 := by
  have hm := act_times ρ f A
  rw [he, hf, Matrix.smul_mul] at hm
  have h (i j : Fin 2) := congrArg (fun X : M K => X i j) hm
  have a := h 0 0
  have b := h 1 1
  have c := h 1 0
  simp [diag, Matrix.mul_apply, Fin.sum_univ_two] at a b c
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ q.ne_zero
    rw [mul_assoc, a, mul_comm]
  · apply mul_right_cancel₀ (q⁻¹).ne_zero
    rw [Units.val_inv_eq_inv_val, mul_assoc, b, mul_comm]
  · calc
      _ = q.val * ((q⁻¹).val * A 1 0) := by rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = _ := by rw [Units.val_inv_eq_inv_val, ← c]; ring

/-- The q² eigenspace is the upper-right matrix line. -/
theorem inertia_line (hf : (ρ f).val = diag q) (hq : q.val ^ 4 ≠ 1)
    (he : act ρ f A = q.val ^ 2 • A) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 1 0 = 0 := by
  obtain ⟨a,b,c⟩ := diagonal_relation hf he
  rw [← pow_add, show (2:ℕ)+2 = 4 by decide] at c
  exact ⟨fixed_scalar_zero (square_ne_one hq) a, fixed_scalar_zero (square_ne_one hq) b,
    fixed_scalar_zero hq c⟩

/-- The trace-zero adjoint action of the diagonal and the transposition
has no nonzero invariants. -/
theorem no_invariants (hf : (ρ f).val = diag q) (hs : (ρ s).val = swap K)
    (hq : q.val ^ 4 ≠ 1) (h2 : (2:K) ≠ 0)
    (ht : A.trace = 0) (ha : act ρ f A = A) (hb : act ρ s A = A) : A = 0 := by
  have hd := diagonal_relation hf (t := 1) (ha.trans (one_smul K A).symm)
  have h10 : A 1 0 = 0 :=
    fixed_scalar_zero (square_ne_one hq) (by simpa using hd.2.2)
  have h := act_times ρ s A
  rw [hb, hs] at h
  have h1 := congrArg (fun X : M K => X 0 0) h
  have h2' := congrArg (fun X : M K => X 0 1) h
  simp [swap, Matrix.mul_apply, Fin.sum_univ_two, h10] at h1 h2'
  rw [Matrix.trace_fin_two, ← h2', ← two_mul] at ht
  have h00 : A 0 0 = 0 := (mul_eq_zero.mp ht).resolve_left h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h10, ← h2', h00]

end Matrices


section Average

variable {π : G →* Q} {ρ : G →* (M K)ˣ} {D : G → M K}

private theorem act_sum {ι : Type*} [Fintype ι] (ρ : G →* (M K)ˣ)
    (g : G) (A : ι → M K) :
    act ρ g (∑ i, A i) = ∑ i, act ρ g (A i) := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul]

private theorem act_smul (ρ : G →* (M K)ˣ) (g : G) (u : K) (A : M K) :
    act ρ g (u • A) = u • act ρ g A := by
  rw [act, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- A cocycle vanishing on the kernel is constant on the quotient fibers. -/
theorem on_fibers (hD : Deriv ρ D)
    (hzero : ∀ t, π t = 1 → coc ρ D t = 0) (x y : G) (hxy : π x = π y) :
    coc ρ D x = coc ρ D y := by
  have hz : π (y⁻¹*x) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
  have h := hD.coc_mul y (y⁻¹*x)
  rw [← mul_assoc, mul_inv_cancel, one_mul, hzero _ hz] at h
  simpa [act] using h

/-- Average over the finite quotient. The inner matrix lies in the trace-zero
subspace, and the denominator is just the size of the quotient. -/
theorem average [Fintype Q] (hπ : Function.Surjective π)
    (hQ : (Fintype.card Q : K) ≠ 0)
    (hD : Deriv ρ D) (hzero : ∀ t, π t = 1 → coc ρ D t = 0) :
    ∃ A : M K, A.trace = 0 ∧ ∀ g, coc ρ D g = A - act ρ g A := by
  let r := Function.surjInv hπ
  have hr (v : Q) : π (r v) = v := Function.surjInv_eq hπ v
  let S := ∑ v : Q, coc ρ D (r v)
  refine ⟨(Fintype.card Q : K)⁻¹ • S, ?_, ?_⟩
  · simp only [S, Matrix.trace_smul, Matrix.trace_sum, hD.coc_trace,
      Finset.sum_const_zero, smul_zero]
  intro g
  have hsum : S = (Fintype.card Q : K) • coc ρ D g + act ρ g S := by
    calc
      S = ∑ v : Q, coc ρ D (r (π g * v)) :=
        (Equiv.sum_comp (Equiv.mulLeft (π g)) (fun v => coc ρ D (r v))).symm
      _ = ∑ v : Q, coc ρ D (g*r v) := by
        apply Finset.sum_congr rfl
        intro v _
        exact on_fibers hD hzero _ _ (by rw [hr, map_mul, hr])
      _ = _ := by
        simp only [S, hD.coc_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul, act_sum]
  rw [act_smul, ← smul_sub, sub_eq_iff_eq_add.mpr hsum, inv_smul_smul₀ hQ]

end Average

section Galois

variable [TopologicalSpace G] [Fintype Q]
variable {π : G →* Q} {ρ : G →* (M K)ˣ} {q : Kˣ} {f s z : G} {degree : G → K}
variable {D E : G → M K}

private theorem Hyp.addOn (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D) (i j : Fin 2) :
    AddOn π (fun g => coc ρ D g i j) := by
  intro g t hg _
  exact congrArg (fun A : M K => A i j) (hD.coc_add g t (h.trivial g hg))

/-- Restriction to the chosen inertia has the prescribed eigenvalue. -/
theorem Hyp.inertia_eigen (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D)
    (hc : IsLocallyConstant (coc ρ D)) :
    act ρ f (coc ρ D z) = q.val^2 • coc ρ D z := by
  rw [← hD.coc_conj f _ (h.trivial _ h.inertia)]
  ext i j
  exact h.tame _ (hc.comp (fun A => A i j)) (h.addOn hD i j)

/-- The single upper entry determines the entire inertia matrix. -/
theorem Hyp.inertia_matrix (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D)
    (hc : IsLocallyConstant (coc ρ D)) :
    coc ρ D z = !![0, upper ρ D z; 0, 0] := by
  obtain ⟨h00, h11, h10⟩ := inertia_line h.frob h.four (h.inertia_eigen hD hc)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, upper]

/-- If the selected entry vanishes, each coefficient on the kernel is
unramified and hence factors through degree. Conjugation then makes the
matrix invariant, and trace zero forces the matrix to vanish. -/
theorem Hyp.kernel_zero (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D)
    (hc : IsLocallyConstant (coc ρ D)) (hz : upper ρ D z = 0)
    (t : G) (ht : π t = 1) : coc ρ D t = 0 := by
  have hz0 : coc ρ D z = 0 := by
    rw [h.inertia_matrix hD hc, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hconj (g : G) : coc ρ D (g*z*g⁻¹) = 0 := by
    rw [hD.coc_conj _ _ (h.trivial _ h.inertia), hz0]
    simp [act]
  have hinv (g : G) : act ρ g (coc ρ D t) = coc ρ D t := by
    rw [← hD.coc_conj g t (h.trivial t ht)]
    have hgt : π (g*t*g⁻¹) = 1 := by
      rw [map_mul, map_mul, ht, mul_one, map_inv, mul_inv_cancel]
    ext i j
    obtain ⟨a,ha⟩ := h.unramified _ (hc.comp (fun A => A i j)) (h.addOn hD i j)
      (fun u => by simp [hconj])
    exact (ha (g*t*g⁻¹) hgt).trans (by rw [h.degree_conj g t ht]; exact (ha t ht).symm)
  exact no_invariants h.frob h.exchange h.four h.two (hD.coc_trace t) (hinv f) (hinv s)

/-- Vanishing of a single inertia coordinate implies a coboundary. -/
theorem Hyp.inner (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D)
    (hc : IsLocallyConstant (coc ρ D)) (hz : upper ρ D z = 0) :
    ∃ A : M K, A.trace = 0 ∧ ∀ g, coc ρ D g = A - act ρ g A :=
  average h.onto h.order hD (h.kernel_zero hD hc hz)

/-- Hence every derivative trace vanishes. -/
theorem Hyp.trace_zero (h : Hyp π ρ q f s z degree) (hD : Deriv ρ D)
    (hc : IsLocallyConstant (coc ρ D)) (hz : upper ρ D z = 0) (g : G) :
    dtrace D g = 0 := by
  obtain ⟨A, _, hA⟩ := h.inner hD hc hz
  exact hD.dtrace_zero A hA g

/-- Proportional upper entries force the traces to be proportional, even
when different deformations have been chosen independently. -/
theorem Hyp.trace_proportional (h : Hyp π ρ q f s z degree)
    (hD : Deriv ρ D) (hcD : IsLocallyConstant (coc ρ D))
    (hE : Deriv ρ E) (hcE : IsLocallyConstant (coc ρ E))
    (a : K) (ha : upper ρ E z = a * upper ρ D z) (g : G) :
    dtrace E g = a * dtrace D g := by
  have hz : upper ρ (E - a • D) z = 0 := by
    rw [upper, coc_sub, coc_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr ha
  have hc : IsLocallyConstant (coc ρ (E - a • D)) := by
    have e : coc ρ (E - a • D) = fun u => coc ρ E u - a • coc ρ D u := by
      funext u
      rw [coc_sub, coc_smul]
    rw [e]
    exact hcE.comp₂ hcD (fun X Y => X - a • Y)
  have h0 := h.trace_zero (hE.sub (hD.smul a)) hc hz g
  rw [dtrace_sub, dtrace_smul, sub_eq_zero] at h0
  exact h0

section Dimension

variable {V I : Type*} [AddCommGroup V] [Module K V]

/-- A family of normalized trace coordinates on V. For example V can be the
vector space of derivations at the residual Hecke character. -/
def Realized (ρ : G →* (M K)ˣ) (θ : V →ₗ[K] (I → K))
    (points : I → G) (weights : I → K) : Prop :=
  ∀ v : V, ∃ D : G → M K, Deriv ρ D ∧ IsLocallyConstant (coc ρ D) ∧
    ∀ i, θ v i = weights i * dtrace D (points i)

theorem Hyp.coord_ne_zero (h : Hyp π ρ q f s z degree)
    {θ : V →ₗ[K] (I → K)} (inj : Function.Injective θ)
    (points : I → G) (weights : I → K)
    {v : V} (hv : v ≠ 0)
    (hD : Deriv ρ D) (hc : IsLocallyConstant (coc ρ D))
    (hθ : ∀ i, θ v i = weights i * dtrace D (points i)) : upper ρ D z ≠ 0 := by
  intro hz
  apply hv
  apply inj
  funext i
  rw [hθ, h.trace_zero hD hc hz, mul_zero, map_zero]
  rfl

/-- The residual upper bound. Even for a vector space not assumed finite,
one vector spans the entire space. -/
theorem Hyp.spanned (h : Hyp π ρ q f s z degree)
    (θ : V →ₗ[K] (I → K)) (inj : Function.Injective θ)
    (points : I → G) (weights : I → K) (real : Realized ρ θ points weights) :
    ∃ v : V, ∀ w : V, ∃ a : K, a • v = w := by
  by_cases hn : ∃ v : V, v ≠ 0
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨D,hD,hcD,hd⟩ := real v
    have hp := h.coord_ne_zero inj points weights hv hD hcD hd
    refine ⟨v, fun w => ?_⟩
    obtain ⟨E,hE,hcE,he⟩ := real w
    let a := upper ρ E z / upper ρ D z
    have ha : upper ρ E z = a * upper ρ D z := (div_mul_cancel₀ _ hp).symm
    refine ⟨a, ?_⟩
    apply inj
    funext i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hd, he,
      h.trace_proportional hD hcD hE hcE a ha]
    ring
  · exact ⟨0, fun w => ⟨0, by rw [smul_zero]; exact (not_ne_iff.mp (fun e => hn ⟨w,e⟩)).symm⟩⟩

theorem Hyp.finrank_le_one (h : Hyp π ρ q f s z degree)
    (θ : V →ₗ[K] (I → K)) (inj : Function.Injective θ)
    (points : I → G) (weights : I → K) (real : Realized ρ θ points weights) :
    Module.finrank K V ≤ 1 := by
  obtain ⟨v,hv⟩ := h.spanned θ inj points weights real
  exact _root_.finrank_le_one v hv

end Dimension
end Galois

end BinaryHecke.GaloisBound
