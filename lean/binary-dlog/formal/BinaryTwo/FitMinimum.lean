import BinaryTwo.Fit
import BinaryTwo.Factors
import BinaryLog.EliminatePrefix

/-!
# One elimination minimizes the degree of the second polynomial

The existing column order places all coefficients of D first, then
those of A in increasing degree. For every feasible pair, a prefix
ending at its last coefficient of A supports a solution. Preservation
of that prefix by elimination gives a minimizing particular solution.
After centering, its two components are the true polynomials.
-/

namespace BinaryTwo

open Polynomial BinaryLog.Radix
open BinaryHermite (F actual)

namespace Fit

variable {K : Type*} [Field K] {d s n : ℕ} {zs : List K} {Ω : Finset K} {R : K → K}

/-- All columns for D, followed by the coefficients of A through m. -/
def front (d s m : ℕ) : List (Col d s) :=
  (List.finRange (d*s+1)).map Sum.inl ++
    ((List.finRange (d*s+1)).take (m+1)).map Sum.inr

theorem front_prefix (d s m : ℕ) : front d s m <+: cols d s := by
  refine ⟨((List.finRange (d*s+1)).drop (m+1)).map Sum.inr, ?_⟩
  rw [front,cols,List.append_assoc,← List.map_append,List.take_append_drop]

theorem mem_take_range (m : ℕ) (i : Fin n) :
    i ∈ (List.finRange n).take (m+1) ↔ i.val ≤ m := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,he⟩
    rw [List.getElem_finRange] at he
    have : j = i.val := congrArg Fin.val he
    omega
  · intro h
    refine ⟨i.val,by rw [List.length_finRange]; omega,?_⟩
    rw [List.getElem_finRange]
    rfl

theorem front_inl (m : ℕ) (i : Fin (d*s+1)) : Sum.inl i ∈ front d s m := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

theorem front_inr (m : ℕ) (i : Fin (d*s+1)) : Sum.inr i ∈ front d s m ↔ i.val ≤ m := by
  simp [front,-List.map_take,mem_take_range]

theorem encode_supported (d s : ℕ) (D A : K[X]) (i : Col d s) (hi : i ∉ front d s A.natDegree) :
    encode d s D A i = 0 := by
  cases i with
  | inl i => exact (hi (front_inl _ i)).elim
  | inr i =>
    rw [front_inr] at hi
    exact coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)

variable [DecidableEq K]

/-- The chosen solution has no larger right degree than any feasible pair. -/
theorem minimal_right (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) {D A : K[X]} (h : Fits d s Ω R D A) :
    (toPoly (fit d s zs R)).2.natDegree ≤ A.natDegree := by
  have hzero := BinaryLog.Eliminate.solve_prefix (matrix d s zs R) (rhs zs.length)
    (rows zs.length) (cols d s) (front d s A.natDegree) mem_cols (front_prefix _ _ _)
    ⟨encode d s D A,encoded_solution hzs h,encode_supported d s D A⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hlt : k < d*s+1
  · let i : Fin (d*s+1) := ⟨k,hlt⟩
    refine (toPoly_coeff (fit d s zs R) i).2.trans (hzero (Sum.inr i) ?_)
    exact fun he => hk.not_ge ((front_inr _ i).mp he)
  · exact coeff_eq_zero_of_natDegree_lt
      ((toPoly_degree (fit d s zs R)).2.trans_lt (by omega))

end Fit

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
  {d s : ℕ} {zs : List K} {Ω : Finset K} {R : K → K}

/-- The usual particular solution, with its original column ordering,
returns both true polynomials in the centered case. -/
theorem fit_eq_true (p : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0)
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) (hc : Central s d x) :
    toPoly (fit d s zs R) = (trueD s x b, trueA s x b u) := by
  have ht := fits_true p b x u hu hR
  have hfit := fit_spec hzs ⟨_,_,ht⟩
  obtain ⟨hD,hA⟩ := Factors.minimal_right p b hb hi x u hu hz hF hR hl hfit hn hc
    (Fit.minimal_right hzs ht)
  exact Prod.ext hD hA

end BinaryTwo
