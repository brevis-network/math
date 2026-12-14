import BinaryCircle.Initialize
import BinaryCircle.BinaryInput

/-!
# Coefficient-list entry point for the two-pencil proof

This module computes the auxiliary fields from the binary presentation.
The assertions about successful answers hold for arbitrary input lists.
The theorem ruling out rejection on valid inputs lists separately the
elliptic trace existence theorem and the two geometric arguments.
-/

namespace BinaryCircle.Universal

open BinaryHecke BinaryHermite
open BinaryTwo.Parameters (q)
open Square (remaining)
open BinaryInput (Bits WellFormed)
open InputEmbedding (Input)

section Typed

variable {n : ℕ} {G : Type*} [Field G] [CharP G 2]
  (D : Input n G) (hG : Nat.card G=2^n) (x y : G)

def large (hn : 4 ≤ n) : Option Report :=
  (fieldsFor D hG hn).bind fun M => ((M.auxiliary hn).fastRun hn x y).1

/-- The comparison and the construction of a true solution apply to
the output of the explicit field search. -/
structure Inputs : Prop where
  traces : ∀ hn : 4 ≤ n, 1 < remaining n (q (2*n)) →
    Model.RealizesCyclicTraces (SmallField.Base n hn)
  geometry : ∀ hn : 4 ≤ n, 1 < remaining n (q (2*n)) →
    ∀ M, fieldsFor D hG hn = some M → M.Geometry hn

theorem Inputs.direct (h : n < 4 ∨ remaining n (q (2*n))=1) : Inputs D hG :=
  ⟨fun hn hl => by omega,fun hn hl => by omega⟩

variable [DecidableEq G]

/-- A public solver for a supplied binary modulus and power basis. -/
def solve : Option Report := fastDispatch n x y fun hn _ => large D hG x y hn

variable (hx : x ≠ 0) (hy : y ≠ 0)
include hx hy

theorem sound (r : Report) (hr : solve D hG x y = some r) : Report.Valid x y r := by
  let _ : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : 2^n ≠ 0))
  let _ : Fintype G := Fintype.ofFinite _
  have hg : Fintype.card G=2^n := Nat.card_eq_fintype_card.symm.trans hG
  refine fastDispatch_sound hg x y hx hy (fun hn _ => large D hG x y hn) ?_ r hr
  intro hn _ r hr
  obtain ⟨M,_,h⟩ := Option.bind_eq_some_iff.mp hr
  exact (M.auxiliary hn).sound hn hg x y hx hy r
    (((M.auxiliary hn).fastRun_spec hn x y).1.symm.trans h)

theorem complete (H : Inputs D hG) : ∃ r, solve D hG x y = some r ∧ Report.Valid x y r := by
  let _ : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : 2^n ≠ 0))
  let _ : Fintype G := Fintype.ofFinite _
  have hg : Fintype.card G=2^n := Nat.card_eq_fintype_card.symm.trans hG
  refine fastDispatch_complete hg x y hx hy (fun hn _ => large D hG x y hn) ?_
  intro hn hl
  obtain ⟨M,hm⟩ := fieldsFor_success D hG hn (H.traces hn hl)
  have ht : Model.RealizesCyclicTraces M.base :=
    initializeAt_traces D hG hn _ (H.traces hn hl) hm
  obtain ⟨r,hr,hv⟩ := (M.auxiliary hn).complete hn hg x y hx hy
    (M.valid hn ht (H.geometry hn hl M hm))
  refine ⟨r,?_,hv⟩
  exact Option.bind_eq_some_iff.mpr ⟨M,hm,((M.auxiliary hn).fastRun_spec hn x y).1.trans hr⟩

theorem result_iff (H : Inputs D hG) (r : Report) :
    solve D hG x y = some r ↔ Report.Valid x y r := by
  refine ⟨sound D hG x y hx hy r,?_⟩
  intro hv
  obtain ⟨r',hr',hv'⟩ := complete D hG x y hx hy H
  rw [hr',hv'.unique hv]

end Typed

variable {n : ℕ} {cs xs ys : Bits}

def handle (n : ℕ) : BinaryInput.Handler n :=
  fun M x y => solve (SmallField.present M) (BinaryInput.card M) x y

/-- All four inputs are ordinary natural numbers or lists of binary
coefficients in order of increasing degree. -/
def run (n : ℕ) (cs xs ys : Bits) : Option Report :=
  BinaryInput.run n cs xs ys (handle n)

theorem handle_sound (M : BinaryInput.Modulus n) (x y : M.Extension) (hx : x≠0) (hy : y≠0) :
    ∀ r, handle n M x y = some r → Report.Valid x y r :=
  sound (SmallField.present M) (BinaryInput.card M) x y hx hy

theorem run_sound (r : Report) (hr : run n cs xs ys = some r) :
    WellFormed n cs xs ys ∧ BinaryInput.check n cs xs ys r=true ∧
      ∃ M : BinaryInput.Modulus n, cs=M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r := by
  obtain ⟨hw,hc⟩ := BinaryInput.check_result _ handle_sound r hr
  exact ⟨hw,hc,BinaryInput.sound _ handle_sound r hr⟩

/-- Hypotheses needed for valid input of degree n. -/
def Theory (n : ℕ) : Prop :=
  ∀ M : BinaryInput.Modulus n, Inputs (SmallField.present M) (BinaryInput.card M)

theorem run_complete (H : Theory n) (hw : WellFormed n cs xs ys) :
    ∃ r, run n cs xs ys=some r ∧ BinaryInput.check n cs xs ys r=true ∧
      ∃ M : BinaryInput.Modulus n, cs=M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r :=
  BinaryInput.complete hw (handle n) fun M x y hx hy =>
    complete (SmallField.present M) (BinaryInput.card M) x y hx hy (H M)

theorem run_iff (H : Theory n) :
    (run n cs xs ys).isSome = true ↔ WellFormed n cs xs ys := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨r,hr⟩ => (run_sound r hr).1,fun hw =>
    let ⟨r,hr,_⟩ := run_complete H hw
    ⟨r,hr⟩⟩

theorem direct (h : n < 4 ∨ remaining n (q (2*n))=1) : Theory n :=
  fun _ => Inputs.direct _ _ h

end BinaryCircle.Universal
