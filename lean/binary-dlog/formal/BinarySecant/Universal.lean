import BinarySecant.Engine
import BinaryCircle.Initialize
import BinaryCircle.BinaryInput

/-!
# Uniform solver in characteristic two

The raw input consists of the degree, the binary defining polynomial
and two coefficient lists. On valid inputs, success is equivalent to
the availability of one ordinary curve in the large branch. The
cyclic-trace theorem is sufficient for that finite existence statement.
The result of every successful computation is verified independently.
-/

namespace BinarySecant

open BinaryCircle BinaryHecke BinaryHermite
open BinaryTwo.Parameters (s q size_input square)
open BinaryHermite.Square (remaining)
open BinaryCircle.SmallField (Base enc)
open BinaryInput (Bits WellFormed)
open InputEmbedding (Input)

/-- The finite existence question, only in the branch that uses a curve. -/
def Ready (n : ℕ) : Prop :=
  ∀ hn : 4 ≤ n, 1 < remaining n (q (2*n)) → Feasible (Base n hn) (2*n) (q (2*n))

/-- The usual cyclic trace realization theorem, specialized to the
small field selected by the deterministic search. -/
def CyclicTraces (n : ℕ) : Prop :=
  ∀ hn : 4 ≤ n, 1 < remaining n (q (2*n)) → Model.RealizesCyclicTraces (Base n hn)

variable {n : ℕ}

theorem CyclicTraces.ready (H : CyclicTraces n) : Ready n :=
  fun hn hl => feasible_of_traces (size_input hn) (enc n hn) (H hn hl)

theorem Ready.direct (h : n < 4 ∨ remaining n (q (2*n))=1) : Ready n :=
  fun hn hl => by omega

section Typed

variable {G : Type*} [Field G] [CharP G 2] (D : Input n G) (hG : Nat.card G=2^n)

def initializeFields (hn : 4 ≤ n) : Option (Fields n G) :=
  initializeAt D hG hn (Parameters.order (2*n) (q (2*n)))

theorem initializeFields_iff (hn : 4 ≤ n) :
    (initializeFields D hG hn).isSome = true ↔ Feasible (Base n hn) (2*n) (q (2*n)) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨M,hm⟩
    obtain ⟨b,_,_⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨b.A,b.c,b.hc,b.card,b.Q,b.order⟩
  · intro t
    exact initializeAt_success D hG hn _
      (CurveSearch.select_spec (enc n hn) (by omega : 2 < 2*n) t)

theorem initializeFields_feasible {hn : 4 ≤ n} {M : Fields n G}
    (hm : initializeFields D hG hn = some M) :
    Feasible M.base (2*n) (q (2*n)) := by
  have h := (initializeFields_iff D hG hn).mp (Option.isSome_iff_exists.mpr ⟨M,hm⟩)
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hm
  exact h

variable (x y : G)

def evaluate (hn : 4 ≤ n) (M : Fields n G) : Option Report :=
  runTower (size_input hn) (square (by omega : 2 ≤ n)) M.enc M.labels M.basis
    (by omega : 4 < 2*n) (M.inject x) (M.inject y)

def large (hn : 4 ≤ n) : Option Report :=
  (initializeFields D hG hn).bind (evaluate x y hn)

variable [DecidableEq G]

def solve : Option Report :=
  fastDispatch n x y fun hn _ => large D hG x y hn

variable (hx : x ≠ 0) (hy : y ≠ 0)
include hx hy

theorem sound (r : Report) (hr : solve D hG x y = some r) : Report.Valid x y r := by
  let _ : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : 2^n ≠ 0))
  let _ : Fintype G := Fintype.ofFinite _
  have hg : Fintype.card G=2^n := Nat.card_eq_fintype_card.symm.trans hG
  refine fastDispatch_sound hg x y hx hy (fun hn _ => large D hG x y hn) ?_ r hr
  intro hn _ r hr
  obtain ⟨M,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  let P := square (by omega : 2 ≤ n)
  let _ : Finite M.ambient := Nat.finite_of_card_ne_zero (M.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype M.ambient := Fintype.ofFinite _
  have hK : Fintype.card M.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans M.card
  exact runTower_sound (size_input hn) P M.enc M.labels M.basis (by omega : 4 < 2*n)
    hK hg M.inject x y hx hy r hr

theorem complete (t : Ready n) : ∃ r, solve D hG x y = some r ∧ Report.Valid x y r := by
  let _ : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : 2^n ≠ 0))
  let _ : Fintype G := Fintype.ofFinite _
  have hg : Fintype.card G=2^n := Nat.card_eq_fintype_card.symm.trans hG
  refine fastDispatch_complete hg x y hx hy (fun hn _ => large D hG x y hn) ?_
  intro hn hl
  obtain ⟨M,hm⟩ := Option.isSome_iff_exists.mp ((initializeFields_iff D hG hn).mpr (t hn hl))
  let P := square (by omega : 2 ≤ n)
  let _ : Finite M.ambient := Nat.finite_of_card_ne_zero (M.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype M.ambient := Fintype.ofFinite _
  have hK : Fintype.card M.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans M.card
  obtain ⟨r,hr,hv⟩ := runTower_complete (size_input hn) P M.enc M.labels M.basis
    (by omega : 4 < 2*n) hK hg M.inject x y hx hy hl (initializeFields_feasible D hG hm)
  exact ⟨r,Option.bind_eq_some_iff.mpr ⟨M,hm,hr⟩,hv⟩

omit hx hy in
theorem ready_of_some (r : Report) (hr : solve D hG x y = some r) : Ready n := by
  intro hn hl
  have hL := hl.trans_eq (FastDispatch.parts_eq hn).2.symm
  rw [solve,fastDispatch,FastDispatch.choose,dif_pos hn] at hr
  dsimp only at hr
  rw [dif_pos hL] at hr
  obtain ⟨M,hm,_⟩ := Option.bind_eq_some_iff.mp hr
  exact (initializeFields_iff D hG hn).mp (Option.isSome_iff_exists.mpr ⟨M,hm⟩)

/-- Exact characterization. In particular the arithmetic does not
depend on the existence theorem used to show the condition Ready. -/
theorem solve_iff (r : Report) :
    solve D hG x y = some r ↔ Ready n ∧ Report.Valid x y r := by
  refine ⟨fun hr => ⟨ready_of_some D hG x y r hr,sound D hG x y hx hy r hr⟩,?_⟩
  rintro ⟨t,hr⟩
  obtain ⟨z,hz,hv⟩ := complete D hG x y hx hy t
  rw [hz,hv.unique hr]

end Typed

/-- No field tables, geometric data or factorization are passed here. -/
def handle (n : ℕ) : BinaryInput.Handler n :=
  fun M x y => solve (SmallField.present M) (BinaryInput.card M) x y

/-- The coefficient-list computation. A rejected input has output
none. A report with answer none proves there is no exponent. -/
def run (n : ℕ) (cs xs ys : Bits) : Option Report :=
  BinaryInput.run n cs xs ys (handle n)

variable {cs xs ys : Bits}

theorem handle_sound (M : BinaryInput.Modulus n) (x y : M.Extension) (hx : x≠0) (hy : y≠0) :
    ∀ r, handle n M x y = some r → Report.Valid x y r :=
  sound (SmallField.present M) (BinaryInput.card M) x y hx hy

theorem run_sound (r : Report) (hr : run n cs xs ys=some r) :
    WellFormed n cs xs ys ∧ BinaryInput.check n cs xs ys r=true ∧
      ∃ M : BinaryInput.Modulus n, cs=M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r := by
  obtain ⟨hw,hc⟩ := BinaryInput.check_result _ handle_sound r hr
  exact ⟨hw,hc,BinaryInput.sound _ handle_sound r hr⟩

theorem run_complete (H : Ready n) (hw : WellFormed n cs xs ys) :
    ∃ r, run n cs xs ys=some r ∧ BinaryInput.check n cs xs ys r=true ∧
      ∃ M : BinaryInput.Modulus n, cs=M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r :=
  BinaryInput.complete hw (handle n) fun M x y hx hy =>
    complete (SmallField.present M) (BinaryInput.card M) x y hx hy H

/-- The only possible refusal on admissible data is absence of the
one prescribed ordinary model, independent of the target and base. -/
theorem run_iff :
    (run n cs xs ys).isSome = true ↔ WellFormed n cs xs ys ∧ Ready n := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨M,x,y,_,_,_,_,_,he⟩ := (BinaryInput.run_iff _ _).mp hr
    exact ⟨(run_sound r hr).1,ready_of_some _ _ x y r he⟩
  · rintro ⟨hw,t⟩
    obtain ⟨r,hr,_⟩ := run_complete t hw
    exact ⟨r,hr⟩

theorem run_of_traces (H : CyclicTraces n) (hw : WellFormed n cs xs ys) :
    ∃ r, run n cs xs ys=some r ∧ BinaryInput.check n cs xs ys r=true ∧
      ∃ M : BinaryInput.Modulus n, cs=M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r :=
  run_complete H.ready hw

end BinarySecant
