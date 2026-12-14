import BinaryHermite.MinimumBasic
import BinaryLog.Eliminate

/-!
# Explicit matrix for a degree-bounded Hermite system

There is one row for each point and derivative order. The first block
of columns gives the polynomial coefficients of indices up to the tested
bound. The remaining block is rectangular, with coefficients above each
auxiliary degree bound ignored. The constant auxiliary polynomial is
hardwired into the right hand side.
-/

namespace BinaryHermite

open Polynomial Matrix

variable {K : Type*} [Field K] {d r n : ℕ}

/-- Coefficients are stored in increasing degree order. -/
noncomputable def polynomial (x : Fin (n+1) → K) : K[X] :=
  ∑ i, monomial i.val (x i)

theorem polynomial_degree (x : Fin (n+1) → K) : (polynomial x).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem polynomial_coeff (x : Fin (n+1) → K) (i : Fin (n+1)) :
    (polynomial x).coeff i.val = x i := by
  rw [polynomial,finsetSum_coeff,Fintype.sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl]
  · intro j hj
    rw [coeff_monomial,if_neg (fun he => hj (Fin.ext he))]

theorem polynomial_of_coeff (P : K[X]) (hp : P.natDegree ≤ n) :
    polynomial (fun i : Fin (n+1) => P.coeff i.val) = P := by
  rw [polynomial,Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' _ (Nat.lt_succ_of_le hp)).symm

namespace System

abbrev Row (l r : ℕ) := Fin l × Fin r
abbrev Aux (d r : ℕ) := Fin r × Fin (r*(d-1)+1)
abbrev Col (d r n : ℕ) := Fin (n+1) ⊕ Aux d r

def rows (l r : ℕ) : List (Row l r) := List.finRange l ×ˢ List.finRange r
def cols (d r n : ℕ) : List (Col d r n) :=
  (List.finRange (n+1)).map Sum.inl ++
    (List.finRange r ×ˢ List.finRange (r*(d-1)+1)).map Sum.inr

theorem mem_rows {l : ℕ} (x : Row l r) : x ∈ rows l r :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem mem_cols (x : Col d r n) : x ∈ cols d r n := by
  rcases x with i | ⟨j,k⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,List.mem_finRange i,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(j,k),
      List.mem_product.mpr ⟨List.mem_finRange j,List.mem_finRange k⟩,rfl⟩))

theorem lengths (l d r n : ℕ) :
    (rows l r).length = l*r ∧ (cols d r n).length = n+1 + r*(r*(d-1)+1) := by
  simp [rows,cols,List.length_product]

/-- The polynomial block of a solution vector. -/
def main (x : Col d r n → K) (i : Fin (n+1)) : K := x (.inl i)

/-- Decode the auxiliary polynomials in the proof of consistency. -/
noncomputable def aux (x : Col d r n → K) (j : ℕ) : K[X] :=
  if j = 0 then 1
  else if hj : j < r then
    ∑ i : Fin (r*(d-1)+1),
      if i.val ≤ j*(d-1) then monomial i.val (x (.inr (⟨j,hj⟩,i))) else 0
  else 0

theorem aux_zero (x : Col d r n → K) : aux x 0 = 1 := by simp [aux]

theorem aux_degree (x : Col d r n → K) {j : ℕ} (hj : j < r) :
    (aux x j).natDegree ≤ j*(d-1) := by
  by_cases h : j = 0
  · rw [h,aux_zero,natDegree_one]; omega
  rw [aux,if_neg h,dif_pos hj]
  apply natDegree_sum_le_of_forall_le
  intro i _
  split
  next hi => exact (natDegree_monomial_le _).trans hi
  next => simp

noncomputable def flatten (d r n : ℕ) (P : K[X]) (A : ℕ → K[X]) : Col d r n → K
  | .inl i => P.coeff i.val
  | .inr (j,k) => (A j.val).coeff k.val

theorem aux_flatten (P : K[X]) (A : ℕ → K[X]) (h0 : A 0 = 1)
    (ha : ∀ j < r, (A j).natDegree ≤ j*(d-1)) (j : Fin r) :
    aux (flatten d r n P A) j.val = A j.val := by
  by_cases h : j.val = 0
  · rw [h,aux_zero,h0]
  have hd := ha _ j.isLt
  have hn : (A j.val).natDegree ≤ r*(d-1) :=
    hd.trans (Nat.mul_le_mul_right _ j.isLt.le)
  rw [aux,if_neg h,dif_pos j.isLt]
  refine Eq.trans ?_ (polynomial_of_coeff _ hn)
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  next hi => dsimp only; rw [coeff_eq_zero_of_natDegree_lt (by omega : (A j.val).natDegree < i.val),
    map_zero]

/-- Product of all linear factors, evaluated at one table location. -/
def value (b : Fin d → K) (z : K) : K := ∏ i, (1 + b i * z)

theorem value_eq (b : Fin d → K) (z : K) : value b z = (F b).eval z := by
  simp [value,F,factor,eval_prod]

def left (b : Fin d → K) (z : K) (j i : ℕ) : K :=
  value b z ^ j * (↑(Nat.fast_choose i j % 2) * z^(i-j))

def right (d : ℕ) (R : K → K) (z : K) (j : Fin r) (p : Aux d r) : K :=
  if p.1 = j then
    if j.val = 0 then 0
    else if p.2.val ≤ j.val*(d-1) then -(R z * z^p.2.val) else 0
  else 0

def rowAt (b : Fin d → K) (R : K → K) (z : K) (j : Fin r) : Col d r n → K
  | .inl i => left b z j.val i.val
  | .inr p => right d R z j p

def matrix (r n : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) :
    Matrix (Row zs.length r) (Col d r n) K :=
  Matrix.of fun p => rowAt b R (zs.get p.1) p.2

def rhs (r : ℕ) (zs : List K) (R : K → K) (p : Row zs.length r) : K :=
  if p.2.val = 0 then R (zs.get p.1) else 0

private theorem left_eval [CharP K 2] (b : Fin d → K) (z : K) (j : ℕ)
    (x : Fin (n+1) → K) :
    ∑ i, left b z j i.val * x i =
      (F b).eval z ^ j * (hasseDeriv j (polynomial x)).eval z := by
  rw [polynomial,map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : ((Nat.fast_choose i.val j % 2 : ℕ) : K) = i.val.choose j := by
    rw [← Nat.choose_eq_fast_choose]
    have h := congrArg (fun u : ℕ => (u : K)) (Nat.mod_add_div (i.val.choose j) 2)
    simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,zero_mul,add_zero] using h
  rw [left,value_eq,hc,hasseDeriv_monomial,eval_monomial]
  ring

private theorem right_eval (R : K → K) (z : K) (j : Fin r) (x : Col d r n → K) :
    ∑ p, right d R z j p * x (.inr p) =
      if j.val = 0 then 0 else -(R z * (aux x j.val).eval z) := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single j]
  · by_cases hj : j.val = 0
    · simp [right,hj]
    rw [if_neg hj,aux,if_neg hj,dif_pos j.isLt,eval_finsetSum,Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [right,ite_true,if_neg hj]
    split
    · rw [eval_monomial]; ring
    · simp
  · intro k hk
    simp [right,hk]

theorem row_iff [CharP K 2] (b : Fin d → K) (R : K → K) (z : K)
    (j : Fin r) (x : Col d r n → K) :
    rowAt b R z j ⬝ᵥ x = (if j.val = 0 then R z else 0) ↔
      (F b).eval z ^ j.val * (hasseDeriv j.val (polynomial (main x))).eval z =
        R z * (aux x j.val).eval z := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [rowAt,right_eval]
  rw [show (∑ i : Fin (n+1), left b z j.val i.val * x (.inl i)) =
      (F b).eval z ^ j.val * (hasseDeriv j.val (polynomial (main x))).eval z
      from left_eval b z _ (main x)]
  by_cases hj : j.val = 0
  · rw [if_pos hj,if_pos hj,hj,aux_zero,eval_one,mul_one,add_zero]
  · rw [if_neg hj,if_neg hj,← sub_eq_add_neg,sub_eq_zero]

variable {zs : List K} {Ω : Finset K} {R : K → K} {b : Fin d → K}

theorem matrix_iff [CharP K 2] (hz : ∀ z, z ∈ zs ↔ z ∈ Ω)
    (x : Col d r n → K) :
    matrix r n b zs R *ᵥ x = rhs r zs R ↔
      Equations r b Ω R (polynomial (main x)) (aux x) := by
  constructor
  · intro he
    refine ⟨aux_zero _,fun j hj => aux_degree _ hj,?_⟩
    intro z hmem j hj
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((hz z).mpr hmem)
    exact (row_iff b R _ ⟨j,hj⟩ x).mp (congrFun he (i,⟨j,hj⟩))
  · intro h
    funext p
    exact (row_iff b R _ p.2 x).mpr <|
      h.value _ ((hz _).mp (zs.get_mem p.1)) _ p.2.isLt

theorem consistent_iff [CharP K 2] (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) :
    (∃ x, matrix r n b zs R *ᵥ x = rhs r zs R) ↔ HasSolution r b Ω R n := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,⟨_,(matrix_iff hz x).mp hx⟩,polynomial_degree _⟩
  · rintro ⟨P,⟨A,hA⟩,hp⟩
    refine ⟨flatten d r n P A,(matrix_iff hz _).mpr ?_⟩
    have hP : polynomial (main (flatten d r n P A)) = P := polynomial_of_coeff P hp
    rw [hP]
    refine ⟨aux_zero _,fun _ hj => aux_degree _ hj,?_⟩
    intro z hmem j hj
    rw [aux_flatten P A hA.first hA.degree ⟨j,hj⟩]
    exact hA.value _ hmem _ hj

end System

end BinaryHermite
