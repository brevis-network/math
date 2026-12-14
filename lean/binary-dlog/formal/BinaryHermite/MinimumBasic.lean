import BinaryHermite.Bisection

/-!
# Minimum Hermite degree and its computation by bounded feasibility tests

The mathematical minimum is specified independently of the linear solver.
A test is only required to be correct through a known feasible upper bound.
-/

namespace BinaryHermite

open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {d r Q n : ℕ} {b : Fin d → K} {Ω : Finset K}
  {R : K → K} {P : K[X]}

/-- A bound on the degree of the single unknown polynomial. -/
def HasSolution (r : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K) (n : ℕ) : Prop :=
  ∃ P, Solves r b Ω R P ∧ P.natDegree ≤ n

theorem HasSolution.mono (h : HasSolution r b Ω R n) {m : ℕ} (hle : n ≤ m) :
    HasSolution r b Ω R m := by
  obtain ⟨P,hP,hdeg⟩ := h
  exact ⟨P,hP,hdeg.trans hle⟩

/-- Zero is a fallback for infeasible systems. Every use in the search
has an explicit feasibility proof. -/
noncomputable def minDegree (r : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K) : ℕ :=
  if h : ∃ n, HasSolution r b Ω R n then Nat.find h else 0

theorem HasSolution.min_le (h : HasSolution r b Ω R n) :
    minDegree r b Ω R ≤ n := by
  have hex : ∃ n, HasSolution r b Ω R n := ⟨n,h⟩
  rw [minDegree,dif_pos hex]
  exact Nat.find_min' hex h

theorem Solves.minDegree_le (h : Solves r b Ω R P) :
    minDegree r b Ω R ≤ P.natDegree :=
  HasSolution.min_le ⟨P,h,le_rfl⟩

theorem minDegree_spec (hex : ∃ P, Solves r b Ω R P) :
    ∃ P, Solves r b Ω R P ∧ P.natDegree = minDegree r b Ω R := by
  obtain ⟨P,hP⟩ := hex
  have he : ∃ n, HasSolution r b Ω R n := ⟨_,P,hP,le_rfl⟩
  have hmin : HasSolution r b Ω R (minDegree r b Ω R) := by
    rw [minDegree,dif_pos he]
    exact Nat.find_spec he
  obtain ⟨C,hC,hdeg⟩ := hmin
  exact ⟨C,hC,Nat.le_antisymm hdeg hC.minDegree_le⟩

/-- A mathematical representative of a minimum-degree solution. -/
noncomputable def minimum (r : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K) : K[X] :=
  if hex : ∃ P, Solves r b Ω R P then (minDegree_spec hex).choose else 0

theorem minimum_spec (hex : ∃ P, Solves r b Ω R P) :
    Solves r b Ω R (minimum r b Ω R) ∧
    (minimum r b Ω R).natDegree = minDegree r b Ω R := by
  rw [minimum,dif_pos hex]
  exact (minDegree_spec hex).choose_spec

theorem minDegree_iff (hex : ∃ P, Solves r b Ω R P) :
    minDegree r b Ω R ≤ n ↔ HasSolution r b Ω R n := by
  obtain ⟨P,hP,hdeg⟩ := minDegree_spec hex
  exact ⟨fun h => ⟨P,hP,hdeg.le.trans h⟩,HasSolution.min_le⟩

/-- Search in `[0,n]` by feasibility of degree bounds. -/
def degreeBy (test : ℕ → Bool) (n : ℕ) : ℕ := (bisect test 0 n).1

theorem degreeBy_eq (test : ℕ → Bool)
    (ht : ∀ m ≤ n, test m = true ↔ HasSolution r b Ω R m)
    (hn : HasSolution r b Ω R n) :
    degreeBy test n = minDegree r b Ω R := by
  have h := bisect_spec test n (fun i j hij hj hi =>
    (ht j hj).mpr (((ht i (hij.trans hj)).mp hi).mono hij)) ((ht n le_rfl).mpr hn)
  obtain ⟨P,hP,hdeg⟩ := hn
  have hu := hP.minDegree_le.trans hdeg
  apply Nat.le_antisymm
  · apply le_of_not_gt
    intro hl
    have he := (ht _ hu).mpr ((minDegree_iff ⟨P,hP⟩).mp le_rfl)
    exact Bool.false_ne_true ((h.2.2 _ hl).symm.trans he)
  · exact ((ht _ h.1).mp h.2.1).min_le

/-- The probes use only field multiplication and powering. -/
def shift (r : ℕ) (b : Fin d → K) (R : K → K) (i : Fin d) (v : ℕ) : K → K :=
  fun z => R z * (1+b i*z)^(r*v)

theorem shift_apply (r : ℕ) (b : Fin d → K) (R : K → K)
    (i : Fin d) (v : ℕ) (z : K) :
    shift r b R i v z = R z * (factor (b i)).eval z ^ (r*v) := by
  simp [shift,factor]

@[simp] theorem shift_zero (r : ℕ) (b : Fin d → K) (R : K → K) (i : Fin d) :
    shift r b R i 0 = R := by
  funext z
  simp [shift]

theorem shift_succ (r : ℕ) (b : Fin d → K) (R : K → K) (i : Fin d) (v : ℕ) :
    shift r b R i (v+1) = fun z => shift r b R i v z * (factor (b i)).eval z ^ r := by
  funext z
  rw [shift_apply,shift_apply,Nat.mul_succ,pow_add,mul_assoc]

/-- First exceptional step for one specified root. -/
noncomputable def pick (r Q : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K)
    (i : Fin d) : ℕ :=
  firstDrop (fun v => minDegree r b Ω (shift r b R i v)) r Q

end BinaryHermite
