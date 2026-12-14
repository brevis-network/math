import BinaryHermite.Minimum
import BinaryHermite.MinimumSystem

/-!
# Executable Hermite feasibility, minimum solutions and probes

The point list is an input. A linear solve followed by substitution decides
feasibility. Bisection on a known degree bound computes the minimum.
The output polynomial is a coefficient vector padded with zeros to the
original bound, so the multiplicity reader can use a fixed number of slots.
-/

namespace BinaryHermite

open Polynomial Matrix

theorem bisect_congr {t u : ℕ → Bool} (lo width : ℕ)
    (he : ∀ i ≤ lo+width, t i = u i) :
    bisect t lo width = bisect u lo width := by
  induction width using Nat.strong_induction_on generalizing lo with
  | h width ih =>
    rw [bisect,bisect]
    by_cases hw : width = 0
    · rw [if_pos hw,if_pos hw]
    rw [if_neg hw,if_neg hw]
    dsimp only
    rw [he _ (by omega)]
    split
    · rw [ih (width/2) (by omega) lo (fun i hi => he i (by omega))]
    · rw [ih (width-width/2-1) (by omega) (lo+width/2+1) (fun i hi => he i (by omega))]

variable {K : Type*} [Field K] [DecidableEq K] {d r Q N : ℕ} {b : Fin d → K}
  {zs : List K} {Ω : Finset K} {R : K → K}

namespace System

/-- An arbitrary candidate if the system is inconsistent. -/
def attempt (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K)
    (n : ℕ) : Col d r n → K :=
  BinaryLog.Eliminate.solve (matrix r n b zs R) (rhs r zs R) (rows zs.length r) (cols d r n)

/-- Test the returned vector by substitution into the same matrix. -/
def check (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (n : ℕ) : Bool :=
  decide (matrix r n b zs R *ᵥ attempt r b zs R n = rhs r zs R)

theorem check_iff [CharP K 2] (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (n : ℕ) :
    check r b zs R n = true ↔ HasSolution r b Ω R n := by
  rw [check,decide_eq_true_eq,← consistent_iff hz]
  exact ⟨fun h => ⟨_,h⟩,
    BinaryLog.Eliminate.solve_correct _ _ _ _ mem_rows mem_cols⟩

theorem attempt_solves [CharP K 2] (hz : ∀ z, z ∈ zs ↔ z ∈ Ω)
    {n : ℕ} (h : HasSolution r b Ω R n) :
    Solves r b Ω R (polynomial (main (attempt r b zs R n))) := by
  have he := (check_iff hz n).mpr h
  rw [check,decide_eq_true_eq] at he
  exact ⟨_,(matrix_iff hz _).mp he⟩

end System

/-- Smallest degree bound found by bisection. -/
def degree (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) : ℕ :=
  degreeBy (System.check r b zs R) N

/-- Coefficients of one solution at the least feasible degree. -/
def lowest (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) : Fin (N+1) → K :=
  let n := degree r b zs R N
  let x := System.attempt r b zs R n
  fun i => if hi : i.val < n+1 then System.main x ⟨i.val,hi⟩ else 0

/-- First drop for a single root, with each degree computed by bisection. -/
def select (r Q : ℕ) (b : Fin d → K) (zs : List K) (R : K → K)
    (N : ℕ) (i : Fin d) : ℕ :=
  firstDrop (fun v => degree r b zs (shift r b R i v) N) r Q

variable [CharP K 2]

theorem degree_eq (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hn : HasSolution r b Ω R N) :
    degree r b zs R N = minDegree r b Ω R :=
  degreeBy_eq _ (fun n _ => System.check_iff hz n) hn

theorem lowest_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hn : HasSolution r b Ω R N) :
    Solves r b Ω R (polynomial (lowest r b zs R N)) ∧
    (polynomial (lowest r b zs R N)).natDegree = minDegree r b Ω R := by
  let n := degree r b zs R N
  let x := System.main (System.attempt r b zs R n)
  let P := polynomial x
  have he : n = minDegree r b Ω R := degree_eq hz hn
  have hlo : HasSolution r b Ω R n := by
    obtain ⟨U,hU,_⟩ := hn
    exact (minDegree_iff ⟨U,hU⟩).mp he.ge
  have hs : Solves r b Ω R P := System.attempt_solves hz hlo
  have hdeg : P.natDegree ≤ n := polynomial_degree x
  have hcoeff : lowest r b zs R N = fun i => P.coeff i.val := by
    funext i
    change (if hi : i.val < n+1 then x ⟨i.val,hi⟩ else 0) = P.coeff i.val
    split
    next hi => exact (polynomial_coeff x ⟨i.val,hi⟩).symm
    next hi => exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [hcoeff,polynomial_of_coeff P (hdeg.trans (he.le.trans hn.min_le))]
  exact ⟨hs,Nat.le_antisymm (hdeg.trans he.le) hs.minDegree_le⟩

/-- If all minimum solutions agree with a specified polynomial, the
computed vector is literally its initial coefficient vector. -/
theorem lowest_eq (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hn : HasSolution r b Ω R N)
    {P : K[X]} (hu : ∀ C, Solves r b Ω R C → C.natDegree = minDegree r b Ω R → C = P) :
    lowest r b zs R N = fun i => P.coeff i.val := by
  obtain ⟨hC,hd⟩ := lowest_spec hz hn
  rw [← hu _ hC hd]
  exact funext fun i => (polynomial_coeff _ i).symm

theorem select_eq (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (i : Fin d)
    (hn : ∀ v ≤ Q, HasSolution r b Ω (shift r b R i v) N) :
    select r Q b zs R N i = pick r Q b Ω R i := by
  unfold select pick firstDrop
  apply congrArg Prod.fst
  apply bisect_congr
  intro v hv
  dsimp only
  simp only [degree_eq hz (hn v (by omega)),degree_eq hz (hn 0 (Nat.zero_le _))]

end BinaryHermite
