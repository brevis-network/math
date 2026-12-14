import BinaryKummer.FamilyDecoder

/-!
# From a Kummer linear table to arbitrary inputs on the indicated family

For `s = 2^a`, `q = s²`, `b*j = q-1` with `s ≥ 256*(4*b)²`, the solver
below serves any input of binary degree dividing `4*a*b`. Its hypotheses
include a verified table for the `q²` linear factors and a generator of
the larger Kummer field. The solver never uses an oracle at the degree
of the smaller inputs. Generating the linear table is a separate step.
-/

noncomputable section

namespace BinaryKummer.Family

open BinaryLog BinaryLog.Pipeline

variable {a s q b j : ℕ} {I L K F : Type*} [Field I] [Field L] [Field K] [Field F]
variable [Fintype I] [Fintype L] [Fintype F]
variable [DecidableEq I] [DecidableEq L] [DecidableEq K]

/-- Convert the large linear logarithms, recover the two logarithms in the
smaller group and solve their linear congruence. -/
def Table.solve (T : Table I L K) (p : Parameters a s q b j)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (g h : K) : Option ℕ :=
  match T.prepare p enc idx with
  | none => none
  | some A =>
    solveWithAdvice (normBase s A.e A.α) (answers A s)
      (small s b) 1 (T.converted s q b j) g h

variable [CharP K 2] [CharP L 2] [PerfectRing K 2]
variable {T : Table I L K}

/-- Direct correctness on the subgroup of order `s^(4*b)-1`. Neither
the input base nor the target has to generate that subgroup. -/
theorem CorrectTable.solve_correct (hT : CorrectTable q T) (p : Parameters a s q b j)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (g h : K) (hg : g^(small s b) = 1) (hh : h^(small s b) = 1) :
    Correct g h (T.solve p enc idx g h) := by
  obtain ⟨A,hprepare,hA,he,hα⟩ := hT.prepare_sound p enc idx
  rw [Table.solve,hprepare]
  let _ : NeZero (s^(4*b)-1) := ⟨p.small_pos.ne'⟩
  let _ : NeZero (small s b) := ⟨p.small_pos.ne'⟩
  have hp : T.generator s q b ^ small s b = 1 := by
    rw [← hT.generator_order p]
    exact pow_orderOf_eq_one _
  have hlog (Y : I) :
      T.generator s q b ^ T.converted s q b j Y = normBase s A.e A.α Y ^ 1 := by
    rw [he,hα,pow_one]
    exact (hT.converted_correct p Y).2.1
  exact solveWithAdvice_correct _ hA.groupOdd hA.exponent _ (short A s) hA.covers
    (one_mul (small s b)) (by decide : 0 < 1) _ hp _ hlog g h hg hh

omit [DecidableEq K] [CharP K 2] [PerfectRing K 2] in
/-- A nonzero element of any supplied binary field of compatible degree
maps into the subgroup on which the decoder is correct. -/
theorem input_period (p : Parameters a s q b j) {n : ℕ} (hn : n ∣ 4*a*b)
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = 2^n)
    (f : E →+* K) {x : E} (hx : x ≠ 0) : f x ^ small s b = 1 := by
  obtain ⟨r,hr⟩ := p.input_dvd hn
  rw [hr, pow_mul,← hE,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hx,map_one,one_pow]

/-- The family statement. The output is the least nonnegative logarithm
or `none` with a proof of nonmembership in the input base's subgroup. -/
theorem CorrectTable.solve_embedded (hT : CorrectTable q T) (p : Parameters a s q b j)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    {n : ℕ} (hn : n ∣ 4*a*b)
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = 2^n)
    (f : E →+* K) (g h : E) (hg : g ≠ 0) (hh : h ≠ 0) :
    Correct g h (T.solve p enc idx (f g) (f h)) :=
  (correct_map f g h _).mp (hT.solve_correct p enc idx _ _
    (input_period p hn hE f hg) (input_period p hn hE f hh))

end BinaryKummer.Family
