import BlackDefs

/-!
# Updating both coefficient lists in one pass

Each row stores a pair of coefficients, ordered from constant to highest
degree. The previous pair contributes the two coefficients shifted by X.
-/

namespace BlackDLP

open Polynomial

variable {K : Type} [Field K]

def rowStep (a b : K) (prev : K × K) : List (K × K) → List (K × K)
  | [] => [prev]
  | (p, r) :: xs => (p * a + prev.1, r * a + p * b + prev.2) :: rowStep a b (p, r) xs

noncomputable def rows (g c : K) (i : ℕ) : List (K × K) :=
  List.ofFn fun j : Fin (i + 1) => ((modulus g i).coeff j.val, (numerator g c i).coeff j.val)

theorem rows_zero (g c : K) : rows g c 0 = [(1, 0)] := by
  simp [rows, modulus, numerator, List.ofFn_succ]

theorem rows_length (g c : K) (i : ℕ) : (rows g c i).length = i + 1 :=
  List.length_ofFn

private theorem modulus_rec (g : K) (i : ℕ) :
    modulus g (i+1) = modulus g i * (X + C (orb g i)) := by
  unfold modulus
  rw [Finset.prod_range_succ]

private theorem numerator_rec (g c : K) (i : ℕ) :
    numerator g c (i+1) =
      numerator g c i * (X + C (orb g i)) + modulus g i * C (orb c i) := by
  unfold numerator modulus
  rw [Finset.sum_range_succ, Finset.sum_mul, Finset.range_add_one,
    Finset.erase_insert Finset.notMem_range_self]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro k hk
    have hki := Finset.mem_range.mp hk
    rw [Finset.erase_insert_of_ne hki.ne', Finset.prod_insert]
    · ac_rfl
    · exact fun h => Finset.notMem_range_self (Finset.mem_of_mem_erase h)
  · exact mul_comm _ _

private def nextPair (a b : K) (v x : K × K) : K × K :=
  (x.1 * a + v.1, x.2 * a + x.1 * b + v.2)

private noncomputable def coeffPair (g c : K) (i j : ℕ) : K × K :=
  ((modulus g i).coeff j, (numerator g c i).coeff j)

private theorem coeffPair_zero (g c : K) (i : ℕ) :
    coeffPair g c (i+1) 0 = nextPair (orb g i) (orb c i) 0 (coeffPair g c i 0) := by
  simp [coeffPair, nextPair, modulus_rec, numerator_rec, mul_add]

private theorem coeffPair_succ (g c : K) (i j : ℕ) :
    coeffPair g c (i+1) (j+1) =
      nextPair (orb g i) (orb c i) (coeffPair g c i j) (coeffPair g c i (j+1)) := by
  simp only [coeffPair, nextPair, modulus_rec, numerator_rec, mul_add, coeff_add,
    coeff_mul_X, coeff_mul_C]
  congr 1 <;> ac_rfl

private theorem coeffPair_high (g c : K) (i j : ℕ) (h : i < j) : coeffPair g c i j = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [coeffPair, modulus, numerator, coeff_one]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [coeffPair_succ, ih j (by omega), ih (j+1) (by omega)]
      simp [nextPair]

/-- Once the current coefficient vanishes beyond the supplied list,
the final output is exactly the last stored pair. -/
private theorem rowStep_ofFn (a b : K) (n : ℕ) (x y : ℕ → K × K) (v : K × K)
    (hend : x n = 0) (h0 : y 0 = nextPair a b v (x 0))
    (hs : ∀ j, y (j+1) = nextPair a b (x j) (x (j+1))) :
    List.ofFn (fun j : Fin (n+1) => y j.val) =
      rowStep a b v (List.ofFn fun j : Fin n => x j.val) := by
  induction n generalizing x y v with
  | zero => simp [List.ofFn_succ, rowStep, h0, hend, nextPair]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun j : Fin (n+1) => x j.val)]
    change y 0 :: List.ofFn (fun j : Fin (n+1) => y (j.val+1)) =
      rowStep a b v (x 0 :: List.ofFn fun j : Fin n => x (j.val+1))
    rw [h0]
    exact congrArg (List.cons _) (ih (fun j => x (j+1)) (fun j => y (j+1))
      (x 0) hend (hs 0) (fun j => hs (j+1)))

theorem rows_succ (g c : K) (i : ℕ) :
    rows g c (i+1) = rowStep (orb g i) (orb c i) (0, 0) (rows g c i) :=
  rowStep_ofFn _ _ (i+1) (coeffPair g c i) (coeffPair g c (i+1)) 0
    (coeffPair_high g c i _ (Nat.lt_succ_self i)) (coeffPair_zero g c i) (coeffPair_succ g c i)

end BlackDLP
