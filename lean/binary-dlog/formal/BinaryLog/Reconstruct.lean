import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Two
import BinaryLog.Moment

/-!
# Recovering a matrix sequence from its second moments and row shifts

A pair of consecutive square matrices is obtained by deleting the last and
the first row of an augmented matrix. We prove the linear reconstruction
statement assuming the augmented matrices span the rectangular matrix space.

* The trace Gram columns span a space of dimension exactly the square of
  the matrix size.
* All linear maps respecting the row shifts act by right multiplication.
* First traces remove this right multiplier. In characteristic two they
  follow from the diagonal second moments.
-/

namespace BinaryLog.Reconstruct

open Matrix

variable {K I U : Type*} [Field K] {m n : ℕ}

abbrev Square (K : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) K
abbrev Window (K : Type*) (m : ℕ) := Matrix (Fin (m + 1)) (Fin m) K

/-- Delete the last row. -/
def upper : Window K m →ₗ[K] Square K m where
  toFun X := X.submatrix Fin.castSucc id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Delete the first row. -/
def lower : Window K m →ₗ[K] Square K m where
  toFun X := X.submatrix Fin.succ id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem upper_apply (X : Window K m) (i j : Fin m) :
    upper X i j = X i.castSucc j := rfl

@[simp] theorem lower_apply (X : Window K m) (i j : Fin m) :
    lower X i j = X i.succ j := rfl

/-- Every window has the designated left and right endpoints. -/
structure Windows (l r : U → I) (T : U → Window K m) (A : I → Square K m) : Prop where
  left (u : U) : upper (T u) = A (l u)
  right (u : U) : lower (T u) = A (r u)
  span : Submodule.span K (Set.range T) = ⊤

/-- Compatibility can be tested on each successive pair of rows. -/
def Shift (l r : U → I) (B : I → Square K m) : Prop :=
  ∀ (u : U) (a b j : Fin m), a.val + 1 = b.val → B (r u) a j = B (l u) b j

theorem Windows.shift {l r : U → I} {T : U → Window K m} {A : I → Square K m}
    (h : Windows l r T A) : Shift l r A := by
  intro u a b j hab
  rw [← h.right u, ← h.left u]
  change T u a.succ j = T u b.castSucc j
  rw [show a.succ = b.castSucc from Fin.ext hab]

private theorem upper_surjective : Function.Surjective (upper (K := K) (m := m)) := by
  intro X
  refine ⟨Matrix.of (fun i j => if h : i.val < m then X ⟨i.val,h⟩ j else 0), ?_⟩
  ext i j
  simp

theorem Windows.square_span {l r : U → I} {T : U → Window K m} {A : I → Square K m}
    (h : Windows l r T A) : Submodule.span K (Set.range A) = ⊤ := by
  have hr : Submodule.span K (Set.range (upper ∘ T)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, h.span, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr upper_surjective
  apply top_unique
  rw [← hr]
  apply Submodule.span_mono
  rintro _ ⟨u, rfl⟩
  exact ⟨l u, (h.left u).symm⟩

/-- Row compatibility for an arbitrary rectangular input. -/
def Respects (F : Square K m →ₗ[K] Square K m) : Prop :=
  ∀ (X : Window K m) (a b j : Fin m), a.val + 1 = b.val →
    F (lower X) a j = F (upper X) b j

theorem Windows.respects {l r : U → I} {T : U → Window K m} {A : I → Square K m}
    (h : Windows l r T A) {F : Square K m →ₗ[K] Square K m}
    (hf : Shift l r (F ∘ A)) : Respects F := by
  intro X a b j hab
  have hX : X ∈ Submodule.span K (Set.range T) := h.span.symm ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    rw [h.left, h.right]
    exact hf u a b j hab
  | zero => simp
  | add X Y _ _ hX hY => simp only [map_add, Matrix.add_apply, hX, hY]
  | smul c X _ hX => simp only [map_smul, Matrix.smul_apply, hX]

/-- Row number `k` is allowed to lie outside the matrix. This gives the boundary
terms in the shift argument the value zero. -/
private def spike (n k : ℕ) (j : Fin m) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i t => if k = i.val ∧ j = t then 1 else 0

private theorem spike_val (i j : Fin m) :
    spike (K := K) m i.val j = single i j 1 := by
  ext a b
  simp [spike, Matrix.single_apply, Fin.ext_iff]

private theorem spike_past (k : ℕ) (hk : m ≤ k) (j : Fin m) :
    spike (K := K) m k j = 0 := by
  ext i t
  have h : k ≠ i.val := by omega
  simp [spike, h]

private theorem upper_spike (k : ℕ) (j : Fin m) :
    upper (spike (K := K) (m + 1) k j) = spike m k j := rfl

private theorem lower_spike (k : ℕ) (j : Fin m) :
    lower (spike (K := K) (m + 1) (k + 1) j) = spike m k j := by
  ext i t
  simp [spike]

private theorem lower_spike_zero (j : Fin m) :
    lower (spike (K := K) (m + 1) 0 j) = 0 := by
  ext i t
  simp [spike]

variable {F : Square K m →ₗ[K] Square K m}

private theorem Respects.slide (hf : Respects F) (j t i i' : Fin m) (k d : ℕ)
    (hd : i.val + d = i'.val) :
    F (spike m k j) i t = F (spike m (k + d) j) i' t := by
  induction d generalizing i' with
  | zero =>
    rw [show i = i' from Fin.ext (by omega), Nat.add_zero]
  | succ d ih =>
    let b : Fin m := ⟨i.val + d, by omega⟩
    have e := hf (spike (m + 1) (k + d + 1) j) b i' t (show i.val + d + 1 = i'.val by omega)
    rw [lower_spike, upper_spike] at e
    rw [ih b rfl]
    exact e

private theorem Respects.off_row (hf : Respects F) (i j a t : Fin m) (hia : i ≠ a) :
    F (single i j 1) a t = 0 := by
  rw [← spike_val]
  rcases lt_or_gt_of_ne (show i.val ≠ a.val from fun e => hia (Fin.ext e)) with h | h
  · let b : Fin m := ⟨a.val - i.val, by omega⟩
    let c : Fin m := ⟨a.val - i.val - 1, by omega⟩
    have e := hf (spike (m + 1) 0 j) c b t (by dsimp [b, c]; omega)
    rw [lower_spike_zero, upper_spike, map_zero, Matrix.zero_apply] at e
    have e' := hf.slide j t b a 0 i.val (by dsimp [b]; omega)
    rw [Nat.zero_add] at e'
    exact e'.symm.trans e.symm
  · let b : Fin m := ⟨m - 1, by omega⟩
    have e := hf.slide j t a b i.val (m - 1 - a.val) (by dsimp [b]; omega)
    rw [spike_past (i.val + (m - 1 - a.val)) (by omega), map_zero, Matrix.zero_apply] at e
    exact e

private theorem Respects.same_row (hf : Respects F) (i j a t : Fin m) :
    F (single i j 1) i t = F (single a j 1) a t := by
  rw [← spike_val, ← spike_val]
  rcases le_total i.val a.val with h | h
  · have e := hf.slide j t i a i.val (a.val - i.val) (by omega)
    rwa [Nat.add_sub_of_le h] at e
  · have e := hf.slide j t a i a.val (i.val - a.val) (by omega)
    rw [Nat.add_sub_of_le h] at e
    exact e.symm

/-- The coefficient matrix is read from traces on elementary matrices. -/
def multiplier (F : Square K m →ₗ[K] Square K m) : Square K m :=
  Matrix.of fun j b => Matrix.trace (F (single b j 1))

private theorem Respects.single_one (hf : Respects F) (i j : Fin m) :
    F (single i j 1) = single i j 1 * multiplier F := by
  ext a b
  by_cases h : i = a
  · subst a
    rw [single_mul_apply_same, one_mul, hf.same_row i j b b]
    change _ = ∑ z, F (single b j 1) z z
    exact (Fintype.sum_eq_single b (fun z hz => hf.off_row b j z z (Ne.symm hz))).symm
  · rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]
    exact hf.off_row i j a b h

theorem Respects.right_mul (hf : Respects F) (X : Square K m) : F X = X * multiplier F := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB => rw [map_add, hA, hB, add_mul]
  | h_std_basis i j c =>
    rw [show single i j c = c • single i j (1 : K) by simp [Matrix.smul_single]]
    rw [map_smul, hf.single_one, Matrix.smul_mul]


theorem Respects.eq_id (hf : Respects F)
    (he : ∀ X : Square K m, Matrix.trace (F X) = Matrix.trace X) : F = LinearMap.id := by
  have hC : multiplier F = 1 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro X
    rw [← hf.right_mul, he, Matrix.mul_one]
  apply LinearMap.ext
  intro X
  rw [hf.right_mul, hC, Matrix.mul_one, LinearMap.id_apply]

/-- The trace coordinates of a matrix against a family of probes. -/
def probe (A : I → Square K m) : Square K m →ₗ[K] (I → K) where
  toFun X i := Matrix.trace (A i * X)
  map_add' X Y := by
    funext i
    simp only [Matrix.mul_add, trace_add, Pi.add_apply]
  map_smul' c X := by
    funext i
    simp only [RingHom.id_apply, Matrix.mul_smul, trace_smul, Pi.smul_apply]

/-- First argument indexes a Gram column, second argument an entry in it. -/
def gram (A : I → Square K m) : I → I → K := probe A ∘ A

theorem gram_apply (A : I → Square K m) (i j : I) :
    gram A i j = Matrix.trace (A j * A i) := rfl

variable {l r : U → I} {T : U → Window K m} {A : I → Square K m}

theorem Windows.probe_injective (h : Windows l r T A) : Function.Injective (probe A) := by
  intro X Y he
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro B
  have hb : B ∈ Submodule.span K (Set.range A) := h.square_span.symm ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨i, rfl⟩ := hB
    exact congrFun he i
  | zero => simp
  | add X Y _ _ hX hY => simp only [Matrix.add_mul, trace_add, hX, hY]
  | smul c X _ hX => simp only [Matrix.smul_mul, trace_smul, hX]

/-- The rank identity determines the matrix size without looking at the matrices. -/
theorem Windows.gram_finrank (h : Windows l r T A) :
    Module.finrank K ↥(Submodule.span K (Set.range (gram A))) = m * m := by
  rw [gram, Set.range_comp, ← Submodule.map_span, h.square_span, Submodule.map_top]
  rw [LinearMap.finrank_range_of_inj h.probe_injective]
  simp [Square, Module.finrank_matrix]

theorem Windows.size_eq {S : U → Window K n} {B : I → Square K n} (h : Windows l r T A)
    (h' : Windows l r S B) (hg : gram A = gram B) : m = n := by
  apply Nat.mul_self_inj.mp
  rw [← h.gram_finrank, ← h'.gram_finrank, hg]

/-- A single system of linear equations on the entries of `D`, with input
Gram columns `G` and first traces `τ`. The row equations and trace equations
are imposed together, so it is unnecessary to choose a basis of chains. -/
structure Decoder (l r : U → I) (G : I → I → K) (τ : I → K)
    (D : (I → K) →ₗ[K] Square K m) : Prop where
  rows : Shift l r (D ∘ G)
  traces (i : I) : Matrix.trace (D (G i)) = τ i

theorem Windows.has_decoder (h : Windows l r T A) :
    ∃ D : (I → K) →ₗ[K] Square K m, Decoder l r (gram A) (Matrix.trace ∘ A) D := by
  obtain ⟨D, hD⟩ := (probe A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.probe_injective)
  have he : D ∘ gram A = A := by
    funext i
    exact DFunLike.congr_fun hD (A i)
  refine ⟨D, ?_, ?_⟩
  · rw [he]
    exact h.shift
  · intro i
    exact congrArg Matrix.trace (congrFun he i)

/-- Every solution recovers every entry of the original matrix family. -/
theorem Windows.recover (h : Windows l r T A) {D : (I → K) →ₗ[K] Square K m}
    (hD : Decoder l r (gram A) (Matrix.trace ∘ A) D) : D ∘ gram A = A := by
  let F := D.comp (probe A)
  have hf : Respects F := h.respects hD.rows
  let tr := Matrix.traceLinearMap (Fin m) K K
  have he : tr.comp F = tr :=
    LinearMap.ext_on_range h.square_span (fun i => hD.traces i)
  have hid : F = LinearMap.id := hf.eq_id (fun X => DFunLike.congr_fun he X)
  funext i
  exact DFunLike.congr_fun hid (A i)

theorem trace_square [CharP K 2] (X : Square K m) :
    Matrix.trace (X * X) = Matrix.trace X ^ 2 := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB =>
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      trace_add, hA, hB, trace_mul_comm B A, add_pow_char, add_assoc]
    rw [← add_assoc (A * B).trace, CharTwo.add_self_eq_zero, zero_add]
  | h_std_basis i j c =>
    by_cases e : i = j
    · subst j
      rw [single_mul_single_same, trace_single_eq_same, trace_single_eq_same, pow_two]
    · rw [single_mul_single_of_ne _ _ _ _ (Ne.symm e), trace_zero, trace_single_eq_of_ne _ _ _ e]
      exact (zero_pow (by decide : (2 : ℕ) ≠ 0)).symm

theorem trace_eq_of_gram [CharP K 2] {B : I → Square K n} (hg : gram A = gram B) :
    Matrix.trace ∘ A = Matrix.trace ∘ B := by
  funext i
  apply frobenius_inj K 2
  simp only [frobenius_def, Function.comp_apply, ← trace_square]
  exact congrFun (congrFun hg i) i

/-- In characteristic two, the second moments alone determine all matrices. -/
theorem Windows.unique_of_gram [CharP K 2] {S : U → Window K m} {B : I → Square K m}
    (h : Windows l r T A) (h' : Windows l r S B) (hg : gram A = gram B) : A = B := by
  obtain ⟨D, hD⟩ := h.has_decoder
  have e := h.recover hD
  rw [trace_eq_of_gram hg, hg] at hD
  rw [hg] at e
  exact e.symm.trans (h'.recover hD)


section Carry

/-- The available single shifts are `1, …, q-2`. -/
abbrev Samples (q : ℕ) := ↥(Set.Icc 1 (q - 2))

/-- Consecutive pairs start at `1, …, q-3`. -/
abbrev Starts (q : ℕ) := ↥(Set.Icc 1 (q - 3))

def first {q : ℕ} (u : Starts q) : Samples q :=
  ⟨u.val, u.property.1, u.property.2.trans (by omega)⟩

def next {q : ℕ} (u : Starts q) : Samples q :=
  ⟨u.val + 1, by
    obtain ⟨hl, hu⟩ := u.property
    exact ⟨by omega, by omega⟩⟩

def sample (p : ℕ → K) (q m : ℕ) (u : Samples q) : Square K m :=
  Moment.transfer p q u.val m

def frames (p : ℕ → K) (q m : ℕ) (u : Starts q) : Window K m :=
  Moment.augmented p q u.val m

/-- The concrete hypothesis used by the reconstruction theorem. -/
def Spans (p : ℕ → K) (q m : ℕ) : Prop :=
  Submodule.span K (Set.range (frames p q m)) = ⊤

variable {q : ℕ} {p p' : ℕ → K}

theorem Spans.windows (h : Spans p q m) :
    Windows first next (frames p q m) (sample p q m) where
  left _ := rfl
  right u := by
    ext i j
    exact Moment.augmented_succ p q u.val m i j
  span := h

/-- Find a carry entry reading a specified coefficient. Choose the first
column whose endpoint is at least `s+2`; only its first three rows are needed. -/
theorem coefficient_index (hm : 3 ≤ m) (hq : 3 ≤ q) {s : ℕ} (hs : s + 1 < q * m) :
    ∃ (u : Samples q) (i j : Fin m), q * (j.val + 1) = s + (i.val + 1 + u.val) := by
  have hex : ∃ j : ℕ, s + 2 ≤ q * (j + 1) := by
    refine ⟨m-1, ?_⟩
    rw [show m - 1 + 1 = m by omega]
    exact hs
  let j := Nat.find hex
  have hj : j < m := by
    have hj' : j ≤ m-1 := Nat.find_min' hex (by
      rw [show m - 1 + 1 = m by omega]
      exact hs)
    omega
  have hd : s + 2 ≤ q * (j + 1) := Nat.find_spec hex
  have he : q * (j + 1) ≤ s + q + 1 := by
    by_cases hz : j = 0
    · rw [hz, zero_add, mul_one]; omega
    · have hp : ¬ s + 2 ≤ q * (j-1+1) := Nat.find_min hex (show j-1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at hp
      rw [Nat.mul_succ]
      omega
  let i := q * (j+1) - (s + q - 1)
  let u := q * (j+1) - (s + i + 1)
  have hi : i < m := by dsimp [i]; omega
  have hu : u ∈ Set.Icc 1 (q-2) := by
    rw [Set.mem_Icc]
    dsimp [u, i]
    omega
  exact ⟨⟨u,hu⟩, ⟨i,hi⟩, ⟨j,hj⟩, by dsimp [u, i]; omega⟩

theorem sample_reads (p : ℕ → K) {u : Samples q} {i j : Fin m} {s : ℕ}
    (h : q * (j.val + 1) = s + (i.val + 1 + u.val)) : sample p q m u i j = p s := by
  simp only [sample, Moment.transfer, Matrix.of_apply, Moment.entry]
  rw [if_pos (by omega), h, Nat.add_sub_cancel]

/-- All coefficients in the support interval are read from any linear decoder. -/
theorem Spans.recover_coefficient (h : Spans p q m)
    {D : (Samples q → K) →ₗ[K] Square K m}
    (hD : Decoder first next (gram (sample p q m)) (Matrix.trace ∘ sample p q m) D)
    {u : Samples q} {i j : Fin m} {s : ℕ}
    (hr : q * (j.val + 1) = s + (i.val + 1 + u.val)) :
    D (gram (sample p q m) u) i j = p s := by
  have he := congrFun (h.windows.recover hD) u
  rw [Function.comp_apply] at he
  rw [he]
  exact sample_reads p hr

/-- Second moments determine both the unknown matrix size and the full sequence
of coefficients, provided all possible nonzero coefficients lie before
`q*m-1` and both families satisfy the augmented spanning condition. -/
theorem coefficient_unique [CharP K 2] (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hp : ∀ s, q * m ≤ s + 1 → p s = 0)
    (hp' : ∀ s, q * n ≤ s + 1 → p' s = 0)
    (h : Spans p q m) (h' : Spans p' q n)
    (hg : gram (sample p q m) = gram (sample p' q n)) :
    m = n ∧ p = p' := by
  have he := h.windows.size_eq h'.windows hg
  subst n
  have hw := h.windows.unique_of_gram h'.windows hg
  refine ⟨rfl, ?_⟩
  funext s
  rcases lt_or_ge (s + 1) (q * m) with hs | hs
  · obtain ⟨u, i, j, hs'⟩ := coefficient_index hm hq hs
    rw [← sample_reads p hs', ← sample_reads p' hs', hw]
  · rw [hp _ hs, hp' _ hs]

end Carry

end BinaryLog.Reconstruct
