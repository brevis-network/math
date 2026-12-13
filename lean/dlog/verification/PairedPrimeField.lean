import DLog

/-!
# Version 1 signed-ball solver on natural-number inputs

A self-contained statement for readers who do not want to work with
units or subgroups. The input promise is that p is prime, 0 < g < p,
and 0 < h < p. The outputs outside this domain have no specification.
The operation count is for the paired arithmetic kernel. Input and output
conversion cost only a polynomial in the bit length of p.
-/

namespace PairedPrimeFieldAnswer

open DLog Filter

/-- The executable part does not take a certificate of primality. -/
def solve (p g h : ℕ) : Option ℕ :=
  if hg : g.Coprime p then
    if hh : h.Coprime p then
      FastPair.solve (ZMod.unitOfCoprime g hg) (ZMod.unitOfCoprime h hh)
    else none
  else none

def Correct (p g h : ℕ) : Option ℕ → Prop
  | none => ∀ j : ℕ, g^j % p ≠ h
  | some i => g^i % p = h ∧ ∀ j : ℕ, j < i → g^j % p ≠ h

private theorem mod_eq {p g h : ℕ} (hg : g.Coprime p) (hh : h.Coprime p) (hb : h < p)
    (j : ℕ) :
    (ZMod.unitOfCoprime g hg)^j = ZMod.unitOfCoprime h hh ↔ g^j % p = h := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
    ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact Iff.of_eq (by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hb])

theorem correct {p g h : ℕ} (hp : p.Prime) (hg : 0 < g) (hgp : g < p)
    (hh : 0 < h) (hhp : h < p) : Correct p g h (solve p g h) := by
  let H := (Nat.coprime_of_lt_prime hg.ne' hgp hp).symm
  let K := (Nat.coprime_of_lt_prime hh.ne' hhp hp).symm
  let _ : Fact p.Prime := ⟨hp⟩
  let G := ZMod.unitOfCoprime g H
  let A := ZMod.unitOfCoprime h K
  rw [solve, dif_pos H, dif_pos K]
  have ht := FastPair.solve_correct G A
  change Correct p g h (FastPair.solve G A)
  cases e : FastPair.solve G A with
  | none =>
    rw [e] at ht
    intro j he
    exact ht (Subgroup.mem_zpowers_iff.mpr ⟨j, by
      rw [zpow_natCast]
      exact (mod_eq H K hhp j).mpr he⟩)
  | some i =>
    rw [e] at ht
    change IsLeast {j : ℕ | G ^ j = A} i at ht
    exact ⟨(mod_eq H K hhp i).mp ht.1,
      fun j hj he => (not_le_of_gt hj) (ht.2 ((mod_eq H K hhp j).mpr he))⟩

/-- The arithmetic-index count of the paired solver on the input units. -/
def charge (p g h A c v : ℕ) : ℕ :=
  if hg : g.Coprime p then
    if hh : h.Coprime p then
      FastPair.operations (ZMod.unitOfCoprime g hg) (ZMod.unitOfCoprime h hh) A c v
    else 0
  else 0

theorem main (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : ℕ, 0 < g → g < p → 0 < h → h < p →
      Correct p g h (solve p g h) ∧
      (charge p g h A c v : ℝ) ≤
        Real.exp ((Real.sqrt 6 + ε) * Real.sqrt (Real.log p * Real.log (Real.log p))) := by
  filter_upwards [FastPair.main A c v hε] with p ht
  intro hp g h hg hgp hh hhp
  refine ⟨correct hp hg hgp hh hhp, ?_⟩
  let H := (Nat.coprime_of_lt_prime hg.ne' hgp hp).symm
  let K := (Nat.coprime_of_lt_prime hh.ne' hhp hp).symm
  rw [charge, dif_pos H, dif_pos K]
  exact (ht hp (ZMod.unitOfCoprime g H) (ZMod.unitOfCoprime h K)).2

-- These checks use the small-input branch of FastPair.
#guard solve 2 1 1 == some 0
#guard solve 7 2 4 == some 2
#guard solve 7 2 3 == none
#guard solve 23 2 12 == some 10
#guard solve 23 2 5 == none

#print axioms correct
#print axioms main
end PairedPrimeFieldAnswer
