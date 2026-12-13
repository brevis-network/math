import Mathlib

/-!
# Exhaustive search over integer matrices

Try the identity first. For radius `r`, read the `n * n` digits of an index
in base `2 * r + 1` as the entries of a matrix, shifted by `-r`. Search
radii in increasing order and return the first successful index.
-/

namespace DLog.MatrixSearch

variable {n : ℕ}

private def decode (r : ℕ) (k : Fin ((2 * r + 1) ^ (n * n))) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((finFunctionFinEquiv.symm k (finProdFinEquiv (i, j))).val : ℤ) - r

private theorem covers (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ (r : ℕ) (k : Fin ((2 * r + 1) ^ (n * n))), decode r k = M := by
  let f : Fin (n * n) → ℤ := fun t =>
    M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let r := Finset.univ.sup fun t => (f t).natAbs
  have hb (t : Fin (n * n)) : (f t).natAbs ≤ r :=
    Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_univ t)
  let d : Fin (n * n) → Fin (2 * r + 1) := fun t =>
    ⟨(f t + r).toNat, by have := hb t; omega⟩
  have hd (t : Fin (n * n)) : ((d t).val : ℤ) - r = f t := by
    have := hb t
    dsimp only [d]
    omega
  refine ⟨r, finFunctionFinEquiv d, ?_⟩
  ext i j
  simp only [decode, Matrix.of_apply, Equiv.symm_apply_apply, hd]
  simp only [f, Equiv.symm_apply_apply]

variable (P : Matrix (Fin n) (Fin n) ℤ → Bool) (h : ∃ M, P M = true)

private theorem hits (h : ∃ M, P M = true) :
    ∃ (r : ℕ) (k : Fin ((2 * r + 1) ^ (n * n))), P (decode r k) = true := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨r, k, hk⟩ := covers M
  exact ⟨r, k, hk.symm ▸ hM⟩

/-- Search for an integer matrix accepted by `P`. The existence proof gives
termination without supplying the algorithm with a witness or a bound. -/
def find : Matrix (Fin n) (Fin n) ℤ :=
  if P 1 then 1
  else
    let r := Nat.find (hits P h)
    decode r (Fin.find (fun k => P (decode r k) = true) (Nat.find_spec (hits P h)))

theorem find_spec : P (find P h) = true := by
  unfold find
  split
  · assumption
  · exact Fin.find_spec (Nat.find_spec (hits P h))

end DLog.MatrixSearch
