import BitDLPBridge
import BitDLPReverse
import Coverage

/-!
# Independent comparison of the two problems

This file is compiled before loading either theorem about the solver.
The machine and arithmetic comparisons preserve the step count, the
degree and all output bits.
-/

namespace BitDLP

open BinaryDLP (poly)

theorem polynomial_time_iff : PolynomialTime ↔ BinaryDLP.PolynomialTime :=
  ⟨fun pt => machine_reverse pt fun w out h => (correct_iff w out).mp h,
    of_polynomial_time⟩

theorem unique_input {n m : Nat} {f g h r s t : Word}
    (a : Valid n f g h) (b : Valid m r s t) (e : f ++ g ++ h = r ++ s ++ t) :
    n = m ∧ f = r ∧ g = s ∧ h = t :=
  PublicAudit.uniqueParsing ((valid_iff ..).mp a) ((valid_iff ..).mp b) e

theorem unique_output {w u v : Word} (a : Correct w u) (b : Correct w v) :
    u = v :=
  PublicAudit.uniqueCorrect ((correct_iff ..).mp a) ((correct_iff ..).mp b)

theorem number_prefix {m n : Nat} {u v : Word} (h : number m ++ u = number n ++ v) :
    m = n ∧ u = v := by
  simp only [number_eq] at h
  exact PublicAudit.numberPrefix h

theorem all_degrees (n : Nat) (hn : 0 < n) : ∃ f g h, Valid n f g h := by
  simpa only [valid_iff] using PublicAudit.allDegrees n hn

theorem all_residues {n : Nat} (hn : 0 < n) {p : Polynomial (ZMod 2)}
    (hm : p.Monic) (hd : p.natDegree = n) (hi : Irreducible p)
    (x y : AdjoinRoot p) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f g h, Valid n f g h ∧ poly f = p ∧
      AdjoinRoot.mk p (poly g) = x ∧ AdjoinRoot.mk p (poly h) = y := by
  simpa only [valid_iff] using PublicAudit.allResidues hn hm hd hi x y hx hy

theorem residue_answer {f g h out : Word} (a : Answer f g h out) :
    let x := AdjoinRoot.mk (poly f) (poly g)
    let y := AdjoinRoot.mk (poly f) (poly h)
    let e := orderOf x
    0 < e ∧ x^e = 1 ∧
    ((∃ j : Nat, j < e ∧ x^j = y ∧ (∀ u : Nat, x^u = y → j ≤ u) ∧
       out = [false,true,false,true] ++ number e ++ [false,true] ++
             number j ++ [false,false,false,false]) ∨
     ((¬∃ j : Nat, x^j = y) ∧ y^e ≠ 1 ∧
       out = [false,true,false,true] ++ number e ++ [false,false,false,false])) := by
  simpa only [number_eq] using PublicAudit.answerMeaning ((answer_iff ..).mp a)

#print axioms polynomial_time_iff
#print axioms unique_input
#print axioms unique_output
#print axioms number_prefix
#print axioms all_degrees
#print axioms all_residues
#print axioms residue_answer

end BitDLP
