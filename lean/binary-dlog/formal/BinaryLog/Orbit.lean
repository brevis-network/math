import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq

/-!
# Recovering a common power and solving for arbitrary bases

The list size and the coverage bound are parameters. They concern a decoder on a
given table of powers. This module does not assume a procedure for computing
that table from a pair of finite field elements.
-/

namespace BinaryLog

open Finset

section MaskCount

variable {M : Type*} [Fintype M]

/-- Three subsets of density strictly greater than two thirds intersect. -/
theorem three_sets_intersect (s t u : Finset M)
    (hs : 2 * Fintype.card M < 3 * s.card) (ht : 2 * Fintype.card M < 3 * t.card)
    (hu : 2 * Fintype.card M < 3 * u.card) : ∃ i, i ∈ s ∧ i ∈ t ∧ i ∈ u := by
  classical
  have hst := card_union_add_card_inter s t
  have hall := card_union_add_card_inter (s ∩ t) u
  have h₁ := card_le_univ (s ∪ t)
  have h₂ := card_le_univ (s ∩ t ∪ u)
  have h : 0 < (s ∩ t ∩ u).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp h
  exact ⟨i, by simpa only [mem_inter, and_assoc] using hi⟩

variable {G T : Type*} [DecidableEq G]

/-- No three distinct inputs with a common table can all enjoy the coverage bound. -/
theorem at_most_two_per_table (table : G → T) (answers : T → M → Finset G)
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (table x) i).card)
    {x y z : G} (hxy : table x = table y) (hxz : table x = table z) :
    x = y ∨ x = z ∨ y = z := by
  classical
  obtain ⟨i, hi, hj, hk⟩ := three_sets_intersect _ _ _ (covers x) (covers y) (covers z)
  have hx := (mem_filter.mp hi).2
  have hy := (mem_filter.mp hj).2
  have hz := (mem_filter.mp hk).2
  rw [← hxy] at hy
  rw [← hxz] at hz
  by_contra! h
  have hsub : ({x, y, z} : Finset G) ⊆ answers (table x) i := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hh := (card_le_card hsub).trans (short _ _)
  simp [h.1, h.2.1, h.2.2] at hh

variable [AddGroup G] [Fintype G]

/-- A table invariant under translating an equality has no nontrivial period
in an odd group if a two-candidate decoder recovers each input for more than
two thirds of all masks. -/
theorem injective_of_two_candidates (table : G → T) (answers : T → M → Finset G)
    (hodd : Odd (Fintype.card G))
    (translate : ∀ x y z, table x = table y → table (x + z) = table (y + z))
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (table x) i).card) :
    Function.Injective table := by
  intro x y h
  let a := x - y
  have ha : table a = table 0 := by
    simpa only [a, sub_eq_add_neg, add_neg_cancel] using translate x y (-y) h
  have hb : table (a + a) = table a := by
    simpa only [zero_add] using translate a 0 a ha
  suffices hzero : a = 0 from sub_eq_zero.mp hzero
  rcases at_most_two_per_table table answers short covers ha hb.symm with he | he | he
  · exact he
  · exact (add_left_cancel (show a + 0 = a + a by simpa using he)).symm
  · obtain ⟨k, hk⟩ := hodd
    have hc : Fintype.card G • a = 0 := card_nsmul_eq_zero
    rw [hk, add_nsmul, mul_nsmul, two_nsmul, ← he, nsmul_zero,
      one_nsmul, zero_add] at hc
    exact hc

omit [AddGroup G] [Fintype G] in
/-- Testing the candidates against the table isolates the exact exponent. -/
theorem verified_candidates [DecidableEq T] (table : G → T) (answers : T → M → Finset G)
    (hinj : Function.Injective table)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (table x) i).card) (x : G) :
    ((univ.biUnion (answers (table x))).filter fun y => table y = table x) = {x} := by
  have h := covers x
  have hpos : 0 < (univ.filter fun i => x ∈ answers (table x) i).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  ext y
  rw [mem_filter, mem_singleton]
  exact ⟨fun hy => hinj hy.2,
    fun hy => hy.symm ▸ ⟨mem_biUnion.mpr ⟨i, mem_filter.mp hi⟩, rfl⟩⟩

end MaskCount

section CommonPowers

variable {I H M : Type*} [Monoid H] [Fintype M] {N : ℕ} [NeZero N]

/-- Evaluation at an exponent represented modulo `N`. -/
def commonPowers (a : I → H) (x : ZMod N) (i : I) : H := a i ^ x.val

/-- Apply the odd-group argument to a tuple of elements of exponent dividing `N`. -/
theorem commonPowers_injective (a : I → H) (hN : Odd N) (ha : ∀ i, a i ^ N = 1)
    (answers : (I → H) → M → Finset (ZMod N))
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (commonPowers a x) i).card) :
    Function.Injective (commonPowers (N := N) a) := by
  apply injective_of_two_candidates _ answers ((ZMod.card N).symm ▸ hN) _ short covers
  intro x y z h
  funext i
  have hix : a i ^ x.val = a i ^ y.val := congrFun h i
  simp only [commonPowers, ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ha i),
    pow_add, hix]

end CommonPowers

section ArbitraryBase

/-- Compute an exponent using Bézout coefficients. The intermediate residue
modulo `N` converts a possibly negative integer into a natural number. -/
def bezoutExponent (N a b : ℕ) : ℕ :=
  ((Nat.gcdA a N * ((b / a.gcd N : ℕ) : ℤ)) % (N : ℤ)).toNat

theorem bezoutExponent_spec {N a b : ℕ} (hN : 0 < N) (h : a.gcd N ∣ b) :
    a * bezoutExponent N a b ≡ b [MOD N] := by
  have ha : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hN.ne'
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_mul, bezoutExponent, Int.toNat_of_nonneg (Int.emod_nonneg _ ha)]
  refine ((Int.mod_modEq _ _).mul_left _).trans ?_
  rw [← mul_assoc]
  have hbez := (Int.gcd_a_modEq a N).mul_right ((b / a.gcd N : ℕ) : ℤ)
  rwa [← Int.natCast_mul, Nat.mul_div_cancel' h] at hbez

/-- The exact period of a solvable linear congruence modulo `N`. -/
theorem periodic_linear_iff {N a x y : ℕ} (hN : 0 < N) :
    a * x ≡ a * y [MOD N] ↔ x ≡ y [MOD N / a.gcd N] := by
  constructor
  · intro h
    rw [Nat.gcd_comm]
    exact Nat.ModEq.cancel_left_div_gcd hN h
  · intro h
    apply (h.mul_left' a).of_dvd
    have hac := Nat.gcd_dvd_left a N
    have hnc := Nat.gcd_dvd_right a N
    calc
      N = a.gcd N * (N / a.gcd N) := (Nat.mul_div_cancel' hnc).symm
      _ ∣ a * (N / a.gcd N) := mul_dvd_mul_right hac _

/-- Solve `a x ≡ b (mod N)` and return the least nonnegative solution. -/
def solveLinear (N a b : ℕ) : Option ℕ :=
  if a.gcd N ∣ b then some (bezoutExponent N a b % (N / a.gcd N)) else none

theorem solveLinear_correct {N a b : ℕ} (hN : 0 < N) :
    match solveLinear N a b with
    | none => ¬∃ x : ℕ, a * x ≡ b [MOD N]
    | some x => a * x ≡ b [MOD N] ∧ ∀ y, a * y ≡ b [MOD N] → x ≤ y := by
  unfold solveLinear
  by_cases hd : a.gcd N ∣ b
  · simp only [hd, if_true]
    have hbez := bezoutExponent_spec hN hd
    constructor
    · exact ((periodic_linear_iff hN).mpr (Nat.mod_modEq _ _)).trans hbez
    · intro y hy
      have he := (periodic_linear_iff hN).mp (hbez.trans hy.symm)
      exact le_trans (le_of_eq he) (Nat.mod_le _ _)
  · simp only [hd, if_false]
    rintro ⟨x, hx⟩
    exact hd ((hx.dvd_iff (Nat.gcd_dvd_right a N)).mp
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a N) x))

/-- Given the two logs to a common base of order `N`, recover the least
logarithm for an arbitrary input base, or prove nonmembership. -/
theorem solve_from_two_logs {H : Type*} [Monoid H] {g h γ : H} {N a b : ℕ}
    (hN : 0 < N) (horder : orderOf γ = N) (hg : γ ^ a = g) (hh : γ ^ b = h) :
    match solveLinear N a b with
    | none => ¬∃ x : ℕ, g ^ x = h
    | some x => g ^ x = h ∧ ∀ y : ℕ, g ^ y = h → x ≤ y := by
  have hiff (x : ℕ) : g ^ x = h ↔ a * x ≡ b [MOD N] := by
    have hfin : IsOfFinOrder γ := orderOf_pos_iff.mp (horder.symm ▸ hN)
    rw [← hg, ← hh, ← pow_mul, hfin.pow_eq_pow_iff_modEq, horder]
  have hc := solveLinear_correct (a := a) (b := b) hN
  cases hx : solveLinear N a b <;> simpa only [hx, hiff] using hc

end ArbitraryBase

section Advice

variable {I H M : Type*} [Monoid H] [Fintype M] {N L B : ℕ}

/-- Check all candidates for agreement with the supplied powers and read
a verified representative. Return zero when no candidate verifies. -/
def readExponent [DecidableEq (I → H)] (bases : I → H)
    (answers : (I → H) → M → Finset (ZMod N)) (t : I → H) : ℕ :=
  let verified := ((univ.biUnion (answers t)).filter fun x => commonPowers bases x = t).image
    ZMod.val
  if h : verified.Nonempty then verified.min' h else 0

theorem readExponent_correct [NeZero N] [DecidableEq (I → H)]
    (bases : I → H) (hN : Odd N) (ha : ∀ i, bases i ^ N = 1)
    (answers : (I → H) → M → Finset (ZMod N))
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (commonPowers bases x) i).card)
    (x : ZMod N) : readExponent bases answers (commonPowers bases x) = x.val := by
  have hinj := commonPowers_injective bases hN ha answers short covers
  have hv := verified_candidates (commonPowers bases) answers hinj covers x
  simp [readExponent, hv]

/-- A matching table of norm logarithms certifies primitivity of the
proposed base, using no factorization of either group order. -/
theorem normLog_certificate (bases : I → H) (ha : ∀ i, bases i ^ N = 1)
    (hinj : Function.Injective (commonPowers (N := N) bases))
    (hBL : B * L = N) (hB : 0 < B) (γ : H) (hγ : γ ^ L = 1)
    (logs : I → ℕ) (hlogs : ∀ i, γ ^ logs i = bases i ^ B) :
    orderOf γ = L := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hγ)
  have he : commonPowers bases ((B * orderOf γ : ℕ) : ZMod N) =
      commonPowers bases (0 : ZMod N) := by
    funext i
    rw [commonPowers, commonPowers, ZMod.val_natCast, ZMod.val_zero, pow_zero,
      pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ha i), pow_mul, ← hlogs, ← pow_mul,
      pow_mul', pow_orderOf_eq_one, one_pow]
  have hd := (ZMod.natCast_eq_zero_iff _ N).mp (hinj he)
  rw [← hBL] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hB hd

/-- Compute a log relative to the certified base from the norm-log table.
Here `B` is the exponent defining the norm. -/
def relativeLog [DecidableEq (I → H)] (bases : I → H)
    (answers : (I → H) → M → Finset (ZMod N)) (B : ℕ) (logs : I → ℕ) (w : H) : ℕ :=
  readExponent bases answers (fun i => w ^ logs i) / B

theorem relativeLog_correct [DecidableEq (I → H)] (bases : I → H) (hBL : B * L = N)
    (hB : 0 < B) (answers : (I → H) → M → Finset (ZMod N))
    (hread : ∀ x : ZMod N, readExponent bases answers (commonPowers bases x) = x.val)
    (γ : H) (logs : I → ℕ) (hlogs : ∀ i, γ ^ logs i = bases i ^ B)
    (x : ℕ) (hx : x < L) :
    relativeLog bases answers B logs (γ ^ x) = x := by
  have hsmall : B * x < N := hBL ▸ Nat.mul_lt_mul_of_pos_left hx hB
  have he : (fun i => (γ ^ x) ^ logs i) =
      commonPowers bases ((B * x : ℕ) : ZMod N) := by
    funext i
    rw [commonPowers, ZMod.val_natCast_of_lt hsmall, pow_mul, ← hlogs,
      ← pow_mul, pow_mul']
  rw [relativeLog, he, hread, ZMod.val_natCast_of_lt hsmall, Nat.mul_div_cancel_left _ hB]

/-- Use two relative logarithms and solve a linear congruence. -/
def solveWithAdvice [DecidableEq (I → H)] (bases : I → H)
    (answers : (I → H) → M → Finset (ZMod N)) (L B : ℕ) (logs : I → ℕ) (g h : H) :
    Option ℕ :=
  solveLinear L (relativeLog bases answers B logs g) (relativeLog bases answers B logs h)

end Advice

/-- Conditional reduction for elements of the smaller multiplicative group.
The table consists of the logs of the `B`th powers of the chosen bases.
The hypotheses on the candidate lists are separate from the table checks.
In a finite field of cardinality `N+1` with subfield of size `L+1`, take
`B = N / L` and use any two nonzero elements of that subfield. -/
theorem solveWithAdvice_correct {I K M : Type*} [Field K] [DecidableEq (I → K)] [Fintype M]
    {N L B : ℕ} [NeZero N] [NeZero L]
    (bases : I → K) (hN : Odd N) (ha : ∀ i, bases i ^ N = 1)
    (answers : (I → K) → M → Finset (ZMod N))
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (univ.filter fun i => x ∈ answers (commonPowers bases x) i).card)
    (hBL : B * L = N) (hB : 0 < B) (γ : K) (hγ : γ ^ L = 1)
    (logs : I → ℕ) (hlogs : ∀ i, γ ^ logs i = bases i ^ B)
    (g h : K) (hg : g ^ L = 1) (hh : h ^ L = 1) :
    match solveWithAdvice bases answers L B logs g h with
    | none => ¬∃ x : ℕ, g ^ x = h
    | some x => g ^ x = h ∧ ∀ y : ℕ, g ^ y = h → x ≤ y := by
  have hinj := commonPowers_injective bases hN ha answers short covers
  have hord := normLog_certificate bases ha hinj hBL hB γ hγ logs hlogs
  have hprim : IsPrimitiveRoot γ L := IsPrimitiveRoot.iff_orderOf.mpr hord
  have hread := readExponent_correct bases hN ha answers short covers
  have hrel := relativeLog_correct bases hBL hB answers hread γ logs hlogs
  have hpow (w : K) (hw : w ^ L = 1) : γ ^ relativeLog bases answers B logs w = w := by
    obtain ⟨x, hx, rfl⟩ := hprim.eq_pow_of_pow_eq_one hw
    rw [hrel x hx]
  exact solve_from_two_logs (NeZero.pos L) hord (hpow g hg) (hpow h hh)

end BinaryLog
