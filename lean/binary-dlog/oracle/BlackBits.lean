import BlackCalls
import Standalone

/-!
# Reading binary coefficients from field labels

Equality with the supplied label for one recovers one coefficient per
call. Keeping the prescribed number of entries retains high zero bits.
-/

namespace BlackDLP

open Polynomial

def readBits {K : Type} (o : K) (xs : List K) : Calls K (List Bool) :=
  match xs with
  | [] => pure []
  | x :: rest => do
    let b ← Calls.test x o
    let bs ← readBits o rest
    pure (b :: bs)

private theorem readBits_exact {K : Type} [Field K] [DecidableEq K] (o : K) (xs : List K) :
    (readBits o xs).value = xs.map (fun x => decide (x = o)) ∧
      (readBits o xs).cost = xs.length := by
  induction xs with
  | nil => simp [readBits]
  | cons x xs ih => simp [readBits, ih.1, ih.2, Nat.add_comm]

theorem readBits_runs {K : Type} [Field K] [DecidableEq K] (ι : ZMod 2 →+* K)
    (p : Polynomial K) (m : ℕ) (hb : Binary p) (hd : p.natDegree < m) :
    ∃ w, (readBits 1 (List.ofFn fun j : Fin m => p.coeff j.val)).Runs w m ∧
      w.length = m ∧ (BinaryDLP.poly w).map ι = p := by
  obtain ⟨hv, hc⟩ := readBits_exact 1 (List.ofFn fun j : Fin m => p.coeff j.val)
  rw [List.map_ofFn] at hv
  rw [List.length_ofFn] at hc
  refine ⟨_, ⟨hv, hc.le⟩, List.length_ofFn, ?_⟩
  ext i
  rw [coeff_map, PublicAudit.coeffPoly, List.getElem?_ofFn]
  split
  next hi => rcases hb i with h | h <;> simp [h]
  next hi => simp [coeff_eq_zero_of_natDegree_lt (hd.trans_le (Nat.le_of_not_gt hi))]

private theorem baseWord_poly (d : ℕ) (hd : 0 < d) :
    BinaryDLP.poly (baseWord d) = X ^ (if d = 1 then 0 else 1 : ℕ) := by
  ext i
  rw [PublicAudit.coeffPoly, baseWord, List.getElem?_ofFn, coeff_X_pow]
  split
  next hi => simp [eq_comm]
  next hi =>
    have hn : i ≠ (if d = 1 then 0 else 1 : ℕ) := by split <;> omega
    simp [hn]

/-- In degree one the nonzero fixed point of squaring is one.
In every higher degree there is room for the representative X. -/
theorem baseWord_spec {K : Type} [Field K] [CharP K 2] (ι : ZMod 2 →+* K)
    {g : K} {d : ℕ} (hg : g ≠ 0) (o : Orbit g d) :
    (baseWord d).length = d ∧ ((BinaryDLP.poly (baseWord d)).map ι).eval g = g := by
  refine ⟨List.length_ofFn, ?_⟩
  rw [baseWord_poly d o.pos, Polynomial.map_pow, map_X, eval_pow, eval_X]
  split
  next he =>
    have h := o.back
    rw [orb, he, pow_one] at h
    rw [pow_zero]
    exact ((eq_zero_or_one_of_sq_eq_self h).resolve_left hg).symm
  next => exact pow_one _

end BlackDLP
