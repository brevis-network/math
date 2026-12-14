import BinaryLog.Eliminate
import BinaryLog.DecoderRank

/-!
# Computing the decoder weights from the second moments

The index orders and every entry of the rectangular matrix are explicit.
The first traces use repeated squaring in the ambient binary field.
Elimination then computes one admissible family of weights.
-/

namespace BinaryLog.Reconstruct.ScalarSystem

open Matrix

variable {n q m : ℕ} {K : Type*} [Field K]

/-- Consecutive positive indices up to the indicated bound. -/
def interval (n : ℕ) : List ↥(Set.Icc 1 n) :=
  (List.finRange n).map fun i => ⟨i.val+1,Nat.succ_pos _,i.isLt⟩

theorem mem_interval (x : ↥(Set.Icc 1 n)) : x ∈ interval n := by
  obtain ⟨hl,hh⟩ := x.property
  exact List.mem_map.mpr
    ⟨⟨x.val-1,by omega⟩,List.mem_finRange _,Subtype.ext (by dsimp; omega)⟩

def cols (q m : ℕ) : List (Col q m) :=
  interval (q-2) ×ˢ (List.finRange m ×ˢ List.finRange m)

def rows (q m : ℕ) : List (Row q m) :=
  (interval (q-3) ×ˢ (List.finRange (m-1) ×ˢ List.finRange m)).map Sum.inl ++
    (interval (q-2)).map Sum.inr

theorem mem_cols (x : Col q m) : x ∈ cols q m := by
  rcases x with ⟨v,a,b⟩
  exact List.mem_product.mpr ⟨mem_interval v,
    List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩⟩

theorem mem_rows (x : Row q m) : x ∈ rows q m := by
  rcases x with (⟨v,a,b⟩ | u)
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(v,a,b),
      List.mem_product.mpr ⟨mem_interval v,
        List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩⟩,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u,mem_interval u,rfl⟩))

theorem index_lengths (q m : ℕ) :
    (cols q m).length = Fintype.card (Col q m) ∧
    (rows q m).length = Fintype.card (Row q m) := by
  simp [cols,rows,interval,List.length_product]

/-- Each entry reads at most two given moments and compares indices. -/
def coefficients (m : ℕ) (G : Samples q → Samples q → K) :
    Matrix (Row q m) (Col q m) K :=
  Matrix.of fun r z =>
    match r with
    | .inl p =>
      (if z.2.1.val = p.2.1.val ∧ z.2.2 = p.2.2 then G (next p.1) z.1 else 0) -
      (if z.2.1.val = p.2.1.val + 1 ∧ z.2.2 = p.2.2 then G (first p.1) z.1 else 0)
    | .inr u => if z.2.1 = z.2.2 then G u z.1 else 0

private theorem mix_spike (v : Samples q) (a b : Fin m) (x : Samples q → K) :
    mix (unpack (Pi.single (v,a,b) 1)) x = Matrix.single a b (x v) := by
  ext i j
  simp [mix_apply,Matrix.sum_apply,unpack,Pi.single_apply,
    Matrix.single_apply,ite_and,mul_ite,eq_comm]

theorem coefficients_eq (m : ℕ) (G : Samples q → Samples q → K) :
    coefficients m G = system m G := by
  ext r z
  rcases z with ⟨v,a,b⟩
  have h := system_apply (m := m) G (Pi.single (v,a,b) 1)
  rw [mulVec_single_one] at h
  have hr : system m G r (v,a,b) = _ := congrFun h r
  rw [hr]
  cases r with
  | inl p =>
    simp only [coefficients,of_apply,observe,LinearMap.coe_mk,AddHom.coe_mk,
      Sum.elim_inl,Function.comp_apply,mix_spike,Matrix.single_apply,Fin.ext_iff]
    rfl
  | inr u =>
    simp only [coefficients,of_apply,observe,LinearMap.coe_mk,AddHom.coe_mk,
      Sum.elim_inr,Function.comp_apply,mix_spike]
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl,trace_single_eq_same]
    · rw [if_neg hab,trace_single_eq_of_ne _ _ _ hab]

/-- Square in the large field `n-1` times. The field itself is never
enumerated by this operation. -/
def binaryRoot (n : ℕ) (x : K) := (fun y : K => y*y)^[n-1] x

theorem binaryRoot_eq (n : ℕ) (x : K) : binaryRoot n x = x^(2^(n-1)) := by
  unfold binaryRoot
  generalize n-1 = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul,sq]

theorem binaryRoot_sq [Fintype K] (hK : Fintype.card K = 2^n) (x : K) :
    binaryRoot n (x^2) = x := by
  have hn : 0 < n := by
    have := Fintype.one_lt_card (α := K)
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hK
    omega
  rw [binaryRoot_eq,← pow_mul,← pow_succ',Nat.sub_add_cancel hn,← hK,FiniteField.pow_card]

variable [DecidableEq K]

def flatWeights (n m : ℕ) (G : Samples q → Samples q → K) : Col q m → K :=
  Eliminate.solve (coefficients m G) (rhs (fun i => binaryRoot n (G i i)))
    (rows q m) (cols q m)

def reconstructed (n m : ℕ) (G : Samples q → Samples q → K) :
    Samples q → Square K m :=
  mix (unpack (flatWeights n m G)) ∘ G

theorem reconstructed_eq [Fintype K] [CharP K 2] (hK : Fintype.card K = 2^n)
    {A : Samples q → Square K m} {T : Starts q → Window K m}
    (h : Windows first next T A) : reconstructed n m (gram A) = A := by
  have ht : (fun i => binaryRoot n (gram A i i)) = Matrix.trace ∘ A := by
    funext i
    rw [gram_apply,trace_square,binaryRoot_sq hK]
    rfl
  apply recover h
  rw [flatWeights,coefficients_eq,ht]
  exact Eliminate.solve_correct _ _ _ _ mem_rows mem_cols (consistent h)

/-- Compute the decoded entries using the known field size, a loop of
squarings and the explicit scalar matrix. -/
theorem reconstructed_sample [Fintype K] [CharP K 2] (hK : Fintype.card K = 2^n)
    {p : ℕ → K} (h : Spans p q m) :
    reconstructed n m (gram (sample p q m)) = sample p q m :=
  reconstructed_eq hK h.windows

end BinaryLog.Reconstruct.ScalarSystem
