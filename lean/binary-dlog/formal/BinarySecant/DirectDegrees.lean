import BinarySecant.Universal
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum.Prime

/-!
# The first degree with a nontrivial retained component

For the standard choice of q, all positive degrees below 31 use the
direct branches. At degree 31 the full Mersenne prime remains. At
degree 40 the standard choice again gives the smooth branch. The
separate reduced-parameter 40-bit example uses a different q.
-/

namespace BinarySecant.DirectDegrees

open BinaryHermite.Square (remaining remaining_dvd)
open BinaryTwo.Parameters (q square q_bound_input size_input)
open BinaryCircle

variable {n Q p : ℕ}

/-- Any covering product of two numbers below the trial bound proves
that the retained order is trivial. The numbers may share factors. -/
theorem smooth_of_cover (P : BinaryHermite.Square n p Q (2*n)) {x y : ℕ}
    (hx : 0 < x) (hx' : x ≤ 2*Q) (hy : 0 < y) (hy' : y ≤ 2*Q)
    (hm : x*y=2^n-1) : remaining n Q=1 := by
  have hc := (P.small_coprime hx hx').mul_left (P.small_coprime hy hy')
  rw [hm] at hc
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (remaining_dvd n Q) dvd_rfl)

/-- A short arithmetic witness for each degree in [4,30]. -/
private def divisor (n : ℕ) : ℕ :=
  if n ≤ 21 then 1 else
  if n%2=0 then 2^(n/2)-1 else
  if n=23 then 47 else if n=25 then 31 else if n=27 then 511 else 233

private theorem witnesses : ∀ i : Fin 27,
    let n := i.val+4
    let x := divisor n
    let y := (2^n-1)/x
    0 < x ∧ x ≤ 2^13*n^2 ∧ 0 < y ∧ y ≤ 2^13*n^2 ∧ x*y=2^n-1 := by
  decide

theorem lower (hn : 4 ≤ n) : 2^13*n^2 ≤ 2*q (2*n) := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (size_input hn).q_lower)
  exact le_of_eq (by ring)

theorem before_31 (hn : 4 ≤ n) (hu : n < 31) : remaining n (q (2*n))=1 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 27, i.val+4=n := ⟨⟨n-4,by omega⟩,by simp; omega⟩
  have h := witnesses i
  rw [hi] at h
  obtain ⟨hx,hx',hy,hy',hm⟩ := h
  exact smooth_of_cover (square (by omega)) hx (hx'.trans (lower hn)) hy
    (hy'.trans (lower hn)) hm

theorem standard_40 : remaining 40 (q (2*40))=1 :=
  smooth_of_cover (square (by decide)) (x:=2^20-1) (y:=2^20+1)
    (by decide) (le_trans (by decide) (lower (by decide)))
    (by decide) (le_trans (by decide) (lower (by decide))) (by decide)

/-- Every prime above 2Q dividing the input order survives the scan. -/
theorem retained_dvd {a : ℕ} (P : BinaryHermite.Square n a Q (2*n))
    (hp : p.Prime) (hd : p ∣ 2^n-1) (hu : 2*Q < p) : p ∣ remaining n Q := by
  rw [← P.smooth_mul] at hd
  exact (hp.dvd_mul.mp hd).resolve_left (fun h => hu.not_ge (P.small_prime hp h))

/-- Changing only the cutoff to 512 retains the factor used in the
separate 40-bit experiment. This is solely an integer calculation. -/
theorem reduced_40 : remaining 40 256 = 61681 := by
  have P : BinaryHermite.Square 40 4 256 (2*40) := ⟨by decide,by decide,rfl,by decide⟩
  have hc := ((P.small_coprime (t:=465) (by decide) (by decide)).mul_left
    (P.small_coprime (t:=85) (by decide) (by decide))).mul_left
    (P.small_coprime (t:=451) (by decide) (by decide))
  apply Nat.dvd_antisymm
  · exact hc.symm.dvd_of_dvd_mul_left (by
      rw [show 465*85*451*61681=2^40-1 by decide]
      exact remaining_dvd _ _)
  · exact retained_dvd P (by norm_num) (by decide) (by decide)

theorem prime_31 : Nat.Prime (2^31-1) :=
  lucas_lehmer_sufficiency 31 (by decide) (by norm_num)

theorem at_31 : remaining 31 (q (2*31)) = 2^31-1 := by
  have hu : 2*q (2*31) < 2^31-1 :=
    (Nat.mul_le_mul_left 2 (q_bound_input (by decide : 4 ≤ 31))).trans_lt (by decide)
  exact Nat.dvd_antisymm (remaining_dvd _ _)
    (retained_dvd (square (by decide)) prime_31 dvd_rfl hu)

theorem first_large :
    1 < remaining 31 (q (2*31)) ∧
      ∀ n, 4 ≤ n → 1 < remaining n (q (2*n)) → 31 ≤ n := by
  refine ⟨by rw [at_31]; decide,?_⟩
  intro n hn hl
  by_contra! h
  rw [before_31 hn h] at hl
  omega

theorem direct (h : n < 31 ∨ n=40) : n<4 ∨ remaining n (q (2*n))=1 := by
  rcases h with h|rfl
  · exact or_iff_not_imp_left.mpr fun hn => before_31 (by omega) h
  · exact Or.inr standard_40

/-- For these degrees the raw input theorem needs no geometric lemma. -/
theorem run_iff (h : n < 31 ∨ n=40) (f x y : BinaryInput.Bits) :
    (BinarySecant.run n f x y).isSome=true ↔ BinaryInput.WellFormed n f x y := by
  rw [BinarySecant.run_iff,and_iff_left (Ready.direct (direct h))]

end BinarySecant.DirectDegrees
