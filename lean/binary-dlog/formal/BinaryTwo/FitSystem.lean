import BinaryTwo.FitBasic

/-!
# Matrix of the two-polynomial interpolation problem

The extra row indexed by `none` fixes the left constant coefficient.
Every other row enforces the equation at one listed point.
-/

namespace BinaryTwo.Fit

open BinaryHermite Polynomial Matrix

variable {K : Type*} [Field K] {d s n : ℕ} {zs : List K} {Ω : Finset K} {R : K → K}

abbrev Col (d s : ℕ) := Fin (d*s+1) ⊕ Fin (d*s+1)
abbrev Row (n : ℕ) := Option (Fin n)

def rows (n : ℕ) : List (Row n) := none :: (List.finRange n).map some

def cols (d s : ℕ) : List (Col d s) :=
  (List.finRange (d*s+1)).map Sum.inl ++ (List.finRange (d*s+1)).map Sum.inr

theorem mem_rows (i : Row n) : i ∈ rows n := by
  cases i <;> simp [rows]

theorem mem_cols (i : Col d s) : i ∈ cols d s := by
  cases i <;> simp [cols]

theorem lengths (d s n : ℕ) :
    (rows n).length = n+1 ∧ (cols d s).length = 2*(d*s+1) := by
  simp [rows,cols,two_mul]

def decode (x : Col d s → K) : Pair d s K :=
  (fun i => x (.inl i),fun i => x (.inr i))

noncomputable def encode (d s : ℕ) (D A : K[X]) : Col d s → K
  | .inl i => D.coeff i.val
  | .inr i => A.coeff i.val

theorem decode_encode {D A : K[X]} (hD : D.natDegree ≤ d*s) (hA : A.natDegree ≤ d*s) :
    toPoly (decode (encode d s D A)) = (D,A) :=
  Prod.ext (polynomial_of_coeff D hD) (polynomial_of_coeff A hA)

theorem view_add (x y : Col d s → K) :
    toPoly (decode (x+y)) = toPoly (decode x) + toPoly (decode y) := by
  simp [toPoly,decode,polynomial,Finset.sum_add_distrib,Prod.mk_add_mk]

theorem view_smul (a : K) (x : Col d s → K) :
    toPoly (decode (a • x)) = a • toPoly (decode x) := by
  apply Prod.ext
  · simp only [toPoly,decode,polynomial,Pi.smul_apply,Prod.smul_fst,
      Finset.smul_sum,smul_monomial]
  · simp only [toPoly,decode,polynomial,Pi.smul_apply,Prod.smul_snd,
      Finset.smul_sum,smul_monomial]

theorem view_zero : toPoly (decode (0 : Col d s → K)) = 0 := by
  apply Prod.ext <;> simp [toPoly,decode,polynomial]

def line (d s : ℕ) (z w a : K) : Col d s → K
  | .inl i => z^i.val
  | .inr i => -(a*w^i.val)

def matrix (d s : ℕ) (zs : List K) (R : K → K) : Matrix (Row zs.length) (Col d s) K :=
  Matrix.of fun j =>
    match j with
    | none => line d s 0 0 0
    | some i => line d s ((zs.get i)^s) (zs.get i) (R (zs.get i))

def rhs (n : ℕ) : Row n → K
  | none => 1
  | some _ => 0

theorem line_dot (z w a : K) (x : Col d s → K) :
    line d s z w a ⬝ᵥ x =
      (toPoly (decode x)).1.eval z - a * (toPoly (decode x)).2.eval w := by
  simp only [dotProduct,Fintype.sum_sum_type,line,toPoly,decode,polynomial,
    eval_finsetSum,eval_monomial,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem matrix_iff (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (x : Col d s → K) :
    matrix d s zs R *ᵥ x = rhs zs.length ↔
      Fits d s Ω R (toPoly (decode x)).1 (toPoly (decode x)).2 := by
  constructor
  · intro h
    have h0 : line d s (0:K) 0 0 ⬝ᵥ x = 1 := congrFun h none
    rw [line_dot,zero_mul,sub_zero] at h0
    refine ⟨(toPoly_degree _).1,(toPoly_degree _).2,h0,?_⟩
    intro z hm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((hz z).mpr hm)
    have hv : line d s ((zs.get i)^s) (zs.get i) (R (zs.get i)) ⬝ᵥ x = 0 := congrFun h (some i)
    rw [line_dot,sub_eq_zero] at hv
    exact hv
  · intro h
    funext j
    cases j with
    | none =>
      change line d s (0:K) 0 0 ⬝ᵥ x = 1
      rw [line_dot,zero_mul,sub_zero,h.one]
    | some i =>
      change line d s ((zs.get i)^s) (zs.get i) (R (zs.get i)) ⬝ᵥ x = 0
      rw [line_dot,sub_eq_zero]
      exact h.value _ ((hz _).mp (zs.get_mem i))

theorem encoded_solution (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) {D A : K[X]} (h : Fits d s Ω R D A) :
    matrix d s zs R *ᵥ encode d s D A = rhs zs.length := by
  rw [matrix_iff hz,decode_encode h.left h.right]
  exact h

variable [DecidableEq K]

def particular (d s : ℕ) (zs : List K) (R : K → K) : Col d s → K :=
  BinaryLog.Eliminate.solve (matrix d s zs R) (rhs zs.length) (rows zs.length) (cols d s)

theorem particular_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hex : ∃ D A, Fits d s Ω R D A) :
    matrix d s zs R *ᵥ particular d s zs R = rhs zs.length := by
  obtain ⟨D,A,h⟩ := hex
  exact BinaryLog.Eliminate.solve_correct _ _ _ _ mem_rows mem_cols ⟨_,encoded_solution hz h⟩

end BinaryTwo.Fit
