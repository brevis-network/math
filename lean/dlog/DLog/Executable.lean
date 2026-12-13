import DLog.Solver
import DLog.RationalFrameSum

/-!
# The discrete logarithm solver with a finite basis-change interface

The only parameter of the program beyond the field inputs is a function
from rational matrices and widths to split dimensions, a permutation, and
an integer matrix. Analytic frames are used in proofs only. A mathematical
choice of valid changes is provided separately from the executable program.
-/

namespace DLog.Executable

open Finset DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.LatticeRecovery DLog.PrimeTable
open DLog.RationalGeometry (QMat QV)
open DLog.RationalFrameSum (Change ofFrame)
open DLog.RationalInput (value)

variable {p d r U : ℕ}

/-- A finite basis change for every rational square phase matrix and width vector. -/
abbrev Changes := ∀ d : ℕ, QMat d → QV (d + d) → Change d d

/-- Evaluate one frequency on one nonempty box with rational arithmetic. -/
def frequency (C : Changes) (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    ℚ × ℚ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p - 1) k
  if ∀ i, 0 < L i then
    let w := generator r
    let A := reducedA g d B w t
    RationalFrameSum.evaluate b (stop b) (corner B U (p - 1) k) L A (reducedC h d B w t)
      (fun i => C d A (RationalProducts.width L i))
  else (0, 0)

/-- Include the rational negative roots, Fourier reconstruction, CRT and search. -/
def search (C : Changes) (g h : (ZMod p)ˣ) (d : ℕ) : Option ℕ :=
  RationalInput.solve g h d (RationalInput.transform (Exponentials.negativeRoot p))
    (frequency C g h)

/-- Executable once supplied with the finite basis-change algorithm. -/
def solve (C : Changes) (g h : (ZMod p)ˣ) : Option ℕ :=
  if p = 2 then some 0 else search C g h (Cost.dimension (Nat.clog 2 p) 5)

/-- The changes agree with the trace used by the reference solver. -/
def Matches (C : Changes) : Prop :=
  ∀ d (A : QMat d) (W : QV (d + d)) (hW : ∀ i, 0 < W i),
    C d A W = ofFrame (Precision.frameOfTrace finSumFinEquiv.symm
      (Precision.oracleTrace HKZ.exists_reduction (A.map (Rat.cast : ℚ → ℝ))
        (fun i => (W i : ℝ)) (fun i => Rat.cast_pos.mpr (hW i))))

/-- A different compatible reduction is also allowed. The orthogonal
witness and the trace are proof data, never arguments to the program. -/
def Valid (C : Changes) : Prop :=
  ∀ d (A : QMat d) (W : QV (d + d)), (∀ i, 0 < W i) →
    ∃ H : Precision.Frame.{0} (A.map (Rat.cast : ℚ → ℝ)) (fun i => (W i : ℝ)),
      C d A W = ofFrame H

variable {C : Changes}

theorem Matches.valid (hC : Matches C) : Valid C := by
  intro d A W hW
  exact ⟨_, hC d A W hW⟩

private theorem trace_congr (A : QMat d) {W V : Fin (d + d) → ℝ}
    (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i) (he : W = V) :
    ofFrame (Precision.frameOfTrace finSumFinEquiv.symm
      (Precision.oracleTrace HKZ.exists_reduction (A.map (Rat.cast : ℚ → ℝ)) W hW)) =
    ofFrame (Precision.frameOfTrace finSumFinEquiv.symm
      (Precision.oracleTrace HKZ.exists_reduction (A.map (Rat.cast : ℚ → ℝ)) V hV)) := by
  subst V
  rfl

theorem Matches.product (hC : Matches C) (b J : ℕ) (A : QMat d) (L : Fin (d + d) → ℕ)
    (hL : ∀ i, 0 < L i) (a : Precision.Active b J L) :
    C d A (RationalProducts.width L a.val) =
      ofFrame (Precision.oracleFrames HKZ.exists_reduction b J L hL
        (A.map (Rat.cast : ℚ → ℝ)) a) := by
  rw [hC d A _ (RationalProducts.width_pos L hL a.val)]
  exact trace_congr A _ (Box.width_pos L hL a.val) (RationalProducts.cast_width L a.val)

theorem frequency_eq (hC : Matches C) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) (t : ℕ) :
    value (frequency C g h U r k t) = Solver.frequency g h U r k t := by
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p - 1) k
  let A := reducedA g d B (generator r) t
  unfold frequency Solver.frequency
  dsimp only
  by_cases hL : ∀ i, 0 < L i
  · rw [if_pos hL, dif_pos hL]
    exact RationalFrameSum.evaluate_eq b (stop b) _ L A _
      (fun i => C d A (RationalProducts.width L i))
      (Precision.oracleFrames HKZ.exists_reduction b (stop b) L hL (realA g d r t))
      (hC.product b (stop b) A L hL)
  · rw [if_neg hL, dif_neg hL]
    apply Complex.ext <;> simp [value]

theorem search_eq (hC : Matches C) (g h : (ZMod p)ˣ) (d : ℕ) :
    search C g h d = Solver.search g h d := by
  rw [search, RationalInput.solve_eq]
  simp_rw [RationalInput.value_transform, frequency_eq hC]
  rfl

theorem solve_eq (hC : Matches C) (g h : (ZMod p)ˣ) :
    solve C g h = Solver.solve g h := by
  simp only [solve, Solver.solve, search_eq hC]

/-- The reference changes exist by the size-reduced HKZ construction.
This definition uses classical selection. The fallback has no positive-width calls. -/
noncomputable def oracleChanges : Changes := fun d A W =>
  if hW : ∀ i, 0 < W i then
    ofFrame (Precision.frameOfTrace finSumFinEquiv.symm
      (Precision.oracleTrace HKZ.exists_reduction (A.map (Rat.cast : ℚ → ℝ))
        (fun i => (W i : ℝ)) (fun i => Rat.cast_pos.mpr (hW i))))
  else ⟨d, d, finSumFinEquiv.symm, 1⟩

theorem oracle_matches : Matches oracleChanges := by
  intro d A W hW
  rw [oracleChanges, dif_pos hW]

theorem oracle_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve oracleChanges g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq oracle_matches]
  exact Solver.solve_correct g h

/-! ## Correctness for any valid choice of changes -/

/-- Positive rational widths give a realizing frame for each retained product. -/
theorem Valid.product (hC : Valid C) (A : QMat d) (L : Fin (d + d) → ℕ)
    (hL : ∀ i, 0 < L i) {J : ℕ} (a : Box.ProductIndex (d + d) J) :
    ∃ H : Precision.Frame.{0} (A.map (Rat.cast : ℚ → ℝ)) (Box.width L a),
      C d A (RationalProducts.width L a) = ofFrame H := by
  rw [← RationalProducts.cast_width]
  exact hC d A _ (RationalProducts.width_pos L hL a)

/-- A family of compatible frames suffices for the aggregate output. -/
theorem Valid.output_eq (hC : Valid C) (b J : ℕ) (z : Fin (d + d) → ℤ)
    (L : Fin (d + d) → ℕ) (hL : ∀ i, 0 < L i) (A : QMat d) (c : QV d) :
    ∃ H : ∀ a : Precision.Active b J L,
        Precision.Frame.{0} (A.map (Rat.cast : ℚ → ℝ)) (Box.width L a.val),
      value (RationalFrameSum.evaluate b J z L A c
        (fun i => C d A (RationalProducts.width L i))) = RationalFrame.output b J z L A c H := by
  choose H hH using fun a : Precision.Active b J L => hC.product A L hL a.val
  exact ⟨H, RationalFrameSum.evaluate_eq b J z L A c _ H hH⟩

theorem frequency_correct [Fact r.Prime] (hC : Valid C) (g h : (ZMod p)ˣ)
    (hp : 3 ≤ p) (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) (hr : 3 ≤ r) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (t : ℕ) :
    ‖value (frequency C g h U r k t) - Pipeline.rationalBox g h U r k t‖ ≤
      Recover.tolerance p r := by
  rw [Recover.indices_eq] at hk
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p - 1) k
  let z := corner B U (p - 1) k
  let A := reducedA g d B (generator r) t
  let c := reducedC h d B (generator r) t
  have hb : 4 ≤ b := Nat.add_le_add (big_enough hp) (big_enough hr)
  have hD : d + d ≤ 2 * b := by unfold b bits; omega
  have hB : 0 < radix p d := by unfold radix; positivity
  obtain ⟨hJ, hcut⟩ := stop_spec hb
  have hs := length_bounds hB hk
  have hL : ∀ i, 0 < L i := fun i => (hs i).1
  obtain ⟨H, he⟩ := hC.output_eq b (stop b) z L hL A c
  unfold frequency
  dsimp only
  rw [if_pos hL, he, rationalBox_eq, Recover.tolerance, ← one_div, ← one_div_pow]
  exact (RationalFrame.error_lt (A := A) hb (by omega : 2 ≤ d + d) hD hJ hcut
    hB (radix_le p r hd) (radix_budget r hd hd') hL (fun i => (hs i).2)
    (volume_bound hd hU r k hk) (realA_bound g h d t) z c H).le

theorem search_correct [Fact p.Prime] (hC : Valid C) (g h : (ZMod p)ˣ) (hp : 3 ≤ p)
    (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) :
    match search C g h d with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  apply RationalInput.solve_rational_correct g h hd
  · exact fun r _ t _ s _ => Exponentials.negativeRoot_error p r t s
  · intro U hU r hr k hk t _
    obtain ⟨hprime, hodd, _⟩ := (table_spec g h d).2.2 r hr
    let : Fact r.Prime := ⟨hprime⟩
    have h₂ := hprime.two_le
    obtain ⟨a, ha⟩ := hodd
    exact frequency_correct hC g h hp hd hd' (by omega) hU hk t

/-- The program returns the least exponent or certifies nonmembership for
every choice that admits valid frames on positive widths. -/
theorem solve_correct [Fact p.Prime] (hC : Valid C) (g h : (ZMod p)ˣ) :
    match solve C g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  by_cases hp : p = 2
  · have he : solve C g h = Solver.solve g h := by
      rw [solve, Solver.solve, if_pos hp, if_pos hp]
    rw [he]
    exact Solver.solve_correct g h
  · have hp' : 3 ≤ p := by
      have h₂ := (Fact.out : Nat.Prime p).two_le
      omega
    rw [solve, if_neg hp]
    obtain ⟨hd, hdn⟩ := Cost.dimension_bounds (big_enough hp') 5
    exact search_correct hC g h hp' hd hdn

private theorem mem_of_least {g h : (ZMod p)ˣ} {i : ℕ}
    (hmin : IsLeast {j : ℕ | g ^ j = h} i) : h ∈ Subgroup.zpowers g := by
  rw [← show g ^ i = h from hmin.1]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) i

/-- For prime inputs, compatible choices can give different rounded
frequencies but the final discrete logarithm is unique. -/
theorem solve_eq_of_valid [Fact p.Prime] (hC : Valid C) (g h : (ZMod p)ˣ) :
    solve C g h = Solver.solve g h := by
  have lhs := solve_correct hC g h
  have rhs := Solver.solve_correct g h
  cases hl : solve C g h <;> cases hr : Solver.solve g h <;> rw [hl] at lhs <;> rw [hr] at rhs
  · exact False.elim (lhs (mem_of_least rhs))
  · exact False.elim (rhs (mem_of_least lhs))
  · exact congrArg some (IsLeast.unique lhs rhs)

end DLog.Executable
