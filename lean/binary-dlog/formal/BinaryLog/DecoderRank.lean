import BinaryLog.Decode
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The finite scalar system for the second-moment decoder

The `Equations` constraints in the decoder are exhibited as a single matrix.
Its rank is exactly `m^4` when the augmented shifts span. This holds over
every field. Characteristic two is used only for obtaining the first traces
from the second moments.
-/

namespace BinaryLog.Reconstruct

open Matrix

namespace ScalarSystem

abbrev Col (q m : ℕ) := Samples q × Fin m × Fin m
abbrev Row (q m : ℕ) := (Starts q × Fin (m-1) × Fin m) ⊕ Samples q

variable {q m : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem row_count (q m : ℕ) :
    Fintype.card (Row q m) = (q-3) * ((m-1) * m) + (q-2) := by
  simp [Row, Starts, Samples, Nat.card_Icc]

theorem col_count (q m : ℕ) : Fintype.card (Col q m) = (q-2) * (m*m) :=
  weight_count q m

private def lo (i : Fin (m-1)) : Fin m := ⟨i.val, by omega⟩
private def hi (i : Fin (m-1)) : Fin m := ⟨i.val + 1, by omega⟩

/-- Take consecutive-row discrepancies and the first traces. -/
def observe : (Samples q → Square K m) →ₗ[K] (Row q m → K) where
  toFun A := Sum.elim
    (fun ij => A (next ij.1) (lo ij.2.1) ij.2.2 - A (first ij.1) (hi ij.2.1) ij.2.2)
    (fun i => (A i).trace)
  map_add' A B := by
    funext x
    cases x with
    | inl p =>
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.add_apply]
      exact add_sub_add_comm _ _ _ _
    | inr p => simp
  map_smul' a A := by
    funext x
    cases x with
    | inl p => simp [mul_sub]
    | inr p => simp

/-- The right side vanishes on the shift equations. -/
def rhs (τ : Samples q → K) : Row q m → K := Sum.elim (fun _ => 0) τ

theorem observe_iff (A : Samples q → Square K m) (τ : Samples q → K) :
    observe A = rhs τ ↔ Shift first next A ∧ ∀ i, (A i).trace = τ i := by
  constructor
  · intro h
    constructor
    · intro u a b j e
      let i : Fin (m-1) := ⟨a.val, by omega⟩
      have eq := congrFun h (Sum.inl (u,i,j))
      change A (next u) (lo i) j - A (first u) (hi i) j = 0 at eq
      rw [show lo i = a from Fin.ext rfl, show hi i = b from Fin.ext e] at eq
      exact sub_eq_zero.mp eq
    · intro i
      exact congrFun h (Sum.inr i)
  · rintro ⟨hr,ht⟩
    funext y
    cases y with
    | inl p => exact sub_eq_zero.mpr (hr _ _ _ _ rfl)
    | inr i => exact ht i

/-- Test an arbitrary linear map on a sequence with values in its domain. -/
def tests (A : Samples q → V) :
    (V →ₗ[K] Square K m) →ₗ[K] (Row q m → K) where
  toFun F := observe (F ∘ A)
  map_add' F G := map_add observe (F ∘ A) (G ∘ A)
  map_smul' a F := map_smul observe a (F ∘ A)

theorem tests_injective {A : Samples q → Square K m} {T : Starts q → Window K m}
    (h : Windows first next T A) :
    Function.Injective (tests (m := m) (K := K) A) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro F hF
  rw [LinearMap.mem_ker] at hF
  have hz : observe (F ∘ A) = rhs 0 := by
    have e : (rhs (0 : Samples q → K) : Row q m → K) = 0 := by
      funext i
      cases i <;> rfl
    rw [e]
    exact hF
  obtain ⟨hs,ht⟩ := (observe_iff _ _).mp hz
  have hf : Respects F := h.respects hs
  let tr := Matrix.traceLinearMap (Fin m) K K
  have he : tr.comp F = 0 := LinearMap.ext_on_range h.square_span ht
  have hC : multiplier F = 0 := by
    ext i j
    exact DFunLike.congr_fun he (Matrix.single j i 1)
  change F = 0
  apply LinearMap.ext
  intro X
  rw [hf.right_mul, hC, Matrix.mul_zero, LinearMap.zero_apply]

/-- Flatten a family of unknown matrices by a triple index. -/
def unpack (x : Col q m → K) : Weights K q m :=
  fun i => Matrix.of fun a b => x (i,a,b)

def linearWeights : (Col q m → K) →ₗ[K] ((Samples q → K) →ₗ[K] Square K m) where
  toFun x := mix (unpack x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    have e : unpack (x + y) = unpack x + unpack y := rfl
    simp only [e, mix_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    have e : unpack (c • x) = c • unpack x := rfl
    simp only [e, mix_apply, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (v i) c _)

theorem linearWeights_surjective (m q : ℕ) :
    Function.Surjective (linearWeights (q := q) (m := m) (K := K)) := by
  intro F
  obtain ⟨W, rfl⟩ := mix_surjective F
  exact ⟨fun p => W p.1 p.2.1 p.2.2, rfl⟩

/-- The entire coefficient matrix depends only on the known Gram columns. -/
noncomputable def system (m : ℕ) (G : Samples q → Samples q → K) :
    Matrix (Row q m) (Col q m) K :=
  LinearMap.toMatrix' ((tests (m := m) (K := K) G).comp linearWeights)

theorem system_apply (G : Samples q → Samples q → K) (x : Col q m → K) :
    system m G *ᵥ x = observe (mix (unpack x) ∘ G) := by
  rw [system, LinearMap.toMatrix'_mulVec]
  rfl

theorem system_iff (G : Samples q → Samples q → K) (τ : Samples q → K) (x : Col q m → K) :
    system m G *ᵥ x = rhs τ ↔ Equations G τ (unpack x) := by
  rw [system_apply, observe_iff, equations_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.rows,h.traces⟩⟩

variable {A : Samples q → Square K m} {T : Starts q → Window K m}

/-- Inserting the Gram columns into a weight map restricts the map to the
image of the probes. Every endomorphism of the square matrices arises this
way, by extending across a linear left inverse of the probes. -/
theorem system_range (h : Windows first next T A) :
    LinearMap.range (system m (gram A)).mulVecLin =
      LinearMap.range (tests (K := K) (m := m) A) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(mix (unpack x)).comp (probe A), ?_⟩
    rw [Matrix.mulVecLin_apply, system_apply]
    rfl
  · rintro ⟨F, rfl⟩
    obtain ⟨D, hD⟩ := (probe A).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr h.probe_injective)
    obtain ⟨x, hx⟩ := linearWeights_surjective m q (F.comp D)
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, system_apply]
    change observe (linearWeights x ∘ gram A) = observe (F ∘ A)
    rw [hx]
    apply congrArg observe
    funext u
    exact congrArg F (DFunLike.congr_fun hD (A u))

/-- The scalar matrix has exactly `m⁴` independent rows. This is the
dimension of the endomorphism space, since the tests are injective. -/
theorem system_rank (h : Windows first next T A) :
    (system m (gram A)).rank = m ^ 4 := by
  rw [Matrix.rank, system_range h, LinearMap.finrank_range_of_inj (tests_injective h),
    Module.finrank_linearMap K K, show m^4 = (m*m)*(m*m) by ring]
  simp [Square, Module.finrank_matrix]

/-- Consistency of the displayed scalar equations, in every characteristic
if the first traces are supplied. -/
theorem consistent (h : Windows first next T A) :
    ∃ x : Col q m → K, system m (gram A) *ᵥ x = rhs (Matrix.trace ∘ A) := by
  obtain ⟨D, hd⟩ := h.has_decoder
  obtain ⟨x, rfl⟩ := linearWeights_surjective m q D
  exact ⟨x, (system_iff _ _ _).mpr ((equations_iff _ _ _).mpr hd)⟩

/-- A solution of the scalar system can be used in the assembly step. -/
theorem recover (h : Windows first next T A) (x : Col q m → K)
    (hx : system m (gram A) *ᵥ x = rhs (Matrix.trace ∘ A)) :
    mix (unpack x) ∘ gram A = A :=
  h.recover ((equations_iff _ _ _).mp ((system_iff _ _ _).mp hx))

/-- On a valid carry input, Gaussian elimination followed by coefficient
assembly can return any solution of this finite scalar system. -/
theorem assemble_correct [CharP K 2] (p : Polynomial K) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hp : p.natDegree + 1 < q * m) (h : Spans p.coeff q m) (x : Col q m → K)
    (hx : system m (gram (sample p.coeff q m)) *ᵥ x =
      rhs (firstTraces (gram (sample p.coeff q m)))) :
    assemble (mix (unpack x) ∘ gram (sample p.coeff q m)) = p := by
  rw [firstTraces_gram] at hx
  rw [recover h.windows x hx]
  exact assemble_sample p hm hq hp

end ScalarSystem

end BinaryLog.Reconstruct
