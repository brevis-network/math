import DLog

/-!
# Prime field theorem on natural-number inputs

A self-contained statement for readers who do not want to work with
units or subgroups. The input promise is that p is prime, 0 < g < p,
and 0 < h < p. The outputs outside this domain have no specification.
The solver uses the finite, streamed rational transform. The work bound
is for the weighted schedule, with coefficient 2√6. The general branch
is expensive even for small primes.
-/

namespace PrimeFieldAnswer

open DLog Filter

/-- The continuous-window solver on natural inputs. -/
def solve (p g h : ℕ) : Option ℕ :=
  if hg : g.Coprime p then
    if hh : h.Coprime p then
      StreamTransform.solve (ZMod.unitOfCoprime g hg) (ZMod.unitOfCoprime h hh)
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
  have ht := StreamTransform.solve_correct G A
  change Correct p g h (StreamTransform.solve G A)
  cases e : StreamTransform.solve G A with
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

/-- The continuous loop charge on the actual bisection trace. -/
noncomputable def charge (p g h A a : ℕ) : ℕ :=
  if hg : g.Coprime p then
    if hh : h.Coprime p then
      StreamTransform.operations (ZMod.unitOfCoprime g hg) (ZMod.unitOfCoprime h hh) A a
    else 0
  else 0

theorem main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : ℕ, 0 < g → g < p → 0 < h → h < p →
      Correct p g h (solve p g h) ∧
      (charge p g h A a : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * Real.sqrt (Real.log p * Real.log (Real.log p))) := by
  filter_upwards [StreamTransform.prime_main A a hε] with p ht
  intro hp g h hg hgp hh hhp
  refine ⟨correct hp hg hgp hh hhp, ?_⟩
  let H := (Nat.coprime_of_lt_prime hg.ne' hgp hp).symm
  let K := (Nat.coprime_of_lt_prime hh.ne' hhp hp).symm
  rw [charge, dif_pos H, dif_pos K]
  exact (ht hp (ZMod.unitOfCoprime g H) (ZMod.unitOfCoprime h K)).2

#guard solve 2 1 1 == some 0

#print axioms correct
#print axioms main
end PrimeFieldAnswer
