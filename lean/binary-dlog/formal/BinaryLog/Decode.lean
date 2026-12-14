import BinaryLog.Reconstruct
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

/-!
# A decoder specified by a linear system over the coefficient field

The input is a Gram table. The size is inferred from its rank. The system
has one unknown square matrix per shift. Its entries are scalars, and all
constraints are linear in those entries. Every solution gives the same
recovered polynomial on the stated domain.

Choices are used to specify a square root, a solution to these explicit
linear equations and a coefficient index. No choice of a hidden exponent
or a hidden polynomial is involved.
-/

namespace BinaryLog.Reconstruct

open Matrix Polynomial
open scoped Classical

variable {K : Type*} [Field K] {q m : ℕ}

/-- Unknowns of the decoder, one scalar per triple of indices. -/
abbrev Weights (K : Type*) (q m : ℕ) := Samples q → Square K m

/-- Equations on the entries of the weights. The rows use consecutive
moments and the diagonal sum uses the first trace. -/
structure Equations (G : Samples q → Samples q → K) (τ : Samples q → K)
    (W : Weights K q m) : Prop where
  rows (u : Starts q) (a b j : Fin m) (h : a.val + 1 = b.val) :
    (∑ v, G (next u) v * W v a j) = ∑ v, G (first u) v * W v b j
  diag (u : Samples q) : (∑ v, G u v * (W v).trace) = τ u

theorem weight_count (q m : ℕ) :
    Fintype.card (Samples q × Fin m × Fin m) = (q - 2) * (m * m) := by
  simp [Samples, Nat.card_Icc]

/-- The linear map whose columns are the unknown weights. -/
def mix (W : Weights K q m) : (Samples q → K) →ₗ[K] Square K m where
  toFun x := ∑ v, x v • W v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

theorem mix_apply (W : Weights K q m) (x : Samples q → K) :
    mix W x = ∑ v, x v • W v := rfl

theorem mix_surjective (D : (Samples q → K) →ₗ[K] Square K m) :
    ∃ W, mix W = D := by
  refine ⟨fun v => D (Pi.single v 1), ?_⟩
  apply LinearMap.ext
  intro x
  have he : (∑ v : Samples q, x v • (Pi.single v 1 : Samples q → K)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [mix_apply]
  simp_rw [← map_smul, ← map_sum, he]

theorem equations_iff (G : Samples q → Samples q → K) (τ : Samples q → K)
    (W : Weights K q m) : Equations G τ W ↔ Decoder first next G τ (mix W) := by
  constructor
  · intro h
    constructor
    · intro u a b j hab
      simp only [Function.comp_apply, mix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact h.rows u a b j hab
    · intro u
      simpa only [mix_apply, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] using h.diag u
  · intro h
    constructor
    · intro u a b j hab
      simpa only [Function.comp_apply, mix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        using h.rows u a b j hab
    · intro u
      simpa only [mix_apply, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] using h.traces u

/-- A total specification. Nonsquares can be mapped to zero. -/
noncomputable def sqrtOrZero (x : K) : K :=
  if h : ∃ y : K, y ^ 2 = x then h.choose else 0

theorem sqrtOrZero_sq [CharP K 2] (x : K) : sqrtOrZero (x ^ 2) = x := by
  have h : ∃ y : K, y ^ 2 = x ^ 2 := ⟨x,rfl⟩
  rw [sqrtOrZero, dif_pos h]
  exact frobenius_inj K 2 h.choose_spec

noncomputable def firstTraces (G : Samples q → Samples q → K) : Samples q → K :=
  fun u => sqrtOrZero (G u u)

theorem firstTraces_gram [CharP K 2] (A : Samples q → Square K m) :
    firstTraces (gram A) = Matrix.trace ∘ A := by
  funext u
  rw [firstTraces, gram_apply, trace_square, sqrtOrZero_sq]
  rfl

theorem Spans.has_weights [CharP K 2] {p : ℕ → K} (h : Spans p q m) :
    ∃ W : Weights K q m, Equations (gram (sample p q m))
      (firstTraces (gram (sample p q m))) W := by
  obtain ⟨D, hd⟩ := h.windows.has_decoder
  obtain ⟨W, rfl⟩ := mix_surjective D
  rw [firstTraces_gram]
  exact ⟨W, (equations_iff _ _ _).mpr hd⟩

theorem Spans.mix_gram [CharP K 2] {p : ℕ → K} (h : Spans p q m) {W : Weights K q m}
    (hW : Equations (gram (sample p q m)) (firstTraces (gram (sample p q m))) W) :
    mix W ∘ gram (sample p q m) = sample p q m := by
  rw [firstTraces_gram] at hW
  exact h.windows.recover ((equations_iff _ _ _).mp hW)

/-- Select any solution of the explicit linear system. For an inconsistent
input, return zero matrices. -/
noncomputable def solve (q m : ℕ) (G : Samples q → Samples q → K) : Weights K q m :=
  if h : ∃ W : Weights K q m, Equations G (firstTraces G) W then h.choose else 0

theorem Spans.solve_correct [CharP K 2] {p : ℕ → K} (h : Spans p q m) :
    mix (solve q m (gram (sample p q m))) ∘ gram (sample p q m) = sample p q m := by
  apply h.mix_gram
  rw [solve, dif_pos h.has_weights]
  exact h.has_weights.choose_spec

/-- Indices of a coefficient are determined by the integer carry relation. -/
def Reads (q m s : ℕ) (z : Samples q × Fin m × Fin m) : Prop :=
  q * (z.2.2.val + 1) = s + (z.2.1.val + 1 + z.1.val)

/-- This search runs only over the finite index set counted by `weight_count`. -/
noncomputable def readEntry (A : Samples q → Square K m) (s : ℕ) : K :=
  if h : ∃ z, Reads q m s z then
    let z := h.choose
    A z.1 z.2.1 z.2.2
  else 0

theorem readEntry_sample (p : ℕ → K) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (s : ℕ) (hs : s + 1 < q * m) : readEntry (sample p q m) s = p s := by
  obtain ⟨u, i, j, h⟩ := coefficient_index hm hq hs
  have hex : ∃ z, Reads q m s z := ⟨(u,i,j), h⟩
  rw [readEntry, dif_pos hex]
  exact sample_reads p hex.choose_spec

/-- Assemble the coefficients with indices strictly below `q*m-1`. -/
noncomputable def assemble (A : Samples q → Square K m) : K[X] :=
  ∑ s ∈ Finset.range (q * m - 1), Polynomial.monomial s (readEntry A s)

theorem assemble_sample (p : K[X]) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hp : p.natDegree + 1 < q * m) : assemble (sample p.coeff q m) = p := by
  ext s
  rw [assemble, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · exact readEntry_sample p.coeff hm hq s (by omega)
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Decode with a prescribed matrix size. The Gram columns are indexed by
first argument, so applying the linear map to each column recovers all shifts. -/
noncomputable def decode (q m : ℕ) (G : Samples q → Samples q → K) : K[X] :=
  assemble (mix (solve q m G) ∘ G)

theorem decode_correct [CharP K 2] (p : K[X]) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hp : p.natDegree + 1 < q * m) (h : Spans p.coeff q m) :
    decode q m (gram (sample p.coeff q m)) = p := by
  rw [decode, h.solve_correct]
  exact assemble_sample p hm hq hp

/-- Extract the size by taking the integer square root of the Gram rank. -/
noncomputable def sizeOfGram (G : Samples q → Samples q → K) : ℕ :=
  Nat.sqrt (Module.finrank K ↥(Submodule.span K (Set.range G)))

theorem Spans.sizeOfGram_eq {p : ℕ → K} (h : Spans p q m) :
    sizeOfGram (gram (sample p q m)) = m := by
  rw [sizeOfGram, h.windows.gram_finrank, Nat.sqrt_eq]

/-- Decode without knowing the matrix size. -/
noncomputable def decodeAuto (q : ℕ) (G : Samples q → Samples q → K) : K[X] :=
  decode q (sizeOfGram G) G

/-- Only the second moments enter this decoder. The assumptions on the hidden
polynomial are used in the proof, never as arguments to the decoder. -/
theorem decodeAuto_correct [CharP K 2] (p : K[X]) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hp : p.natDegree + 1 < q * m) (h : Spans p.coeff q m) :
    decodeAuto q (gram (sample p.coeff q m)) = p := by
  rw [decodeAuto, h.sizeOfGram_eq]
  exact decode_correct p hm hq hp h


/-- Even off the promised domain, the inferred size squared never exceeds
the number of columns. -/
theorem sizeOfGram_sq_le (G : Samples q → Samples q → K) :
    sizeOfGram G * sizeOfGram G ≤ q - 2 := by
  have e := (Submodule.span K (Set.range G)).finrank_le
  rw [Module.finrank_pi] at e
  have c : Fintype.card (Samples q) = q-2 := by simp [Samples, Nat.card_Icc]
  rw [c] at e
  exact (Nat.sqrt_le _).trans e

/-- Every solve in the automatic decoder has at most `(q-2)^2` scalar
unknowns, also when applied to a table that fails the spanning test. -/
theorem decodeAuto_weight_bound (G : Samples q → Samples q → K) :
    Fintype.card (Samples q × Fin (sizeOfGram G) × Fin (sizeOfGram G)) ≤ (q-2)^2 := by
  rw [weight_count, pow_two]
  exact Nat.mul_le_mul_left _ (sizeOfGram_sq_le G)

theorem decode_natDegree_le (G : Samples q → Samples q → K) :
    (decode q m G).natDegree ≤ q * m - 1 := by
  unfold decode assemble
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le

theorem decodeAuto_natDegree_le (G : Samples q → Samples q → K) :
    (decodeAuto q G).natDegree ≤ q * Nat.sqrt (q-2) := by
  apply (decode_natDegree_le G).trans
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr (sizeOfGram_sq_le G)))

end BinaryLog.Reconstruct
