import BinaryLog.PrimePower

/-!
# Recovering a generator by Bézout

For a joint generating list and a set of logarithms with a common base,
the gcd of the coordinates and the modulus is one. Keeping track of the
group elements during the extended gcd calculation reconstructs that base.
-/

namespace BinaryHecke.Normalize

open BinaryLog

variable {I K : Type*} [Field K] {L : ℕ}

/-- Accumulate the gcd and the same linear combination in the subgroup.
The initial exponent is L and its group representative is the identity. -/
def bezout (L : ℕ) (A : I → K) (logs : I → ℕ) : List I → ℕ × K
  | [] => (L,1)
  | i :: is =>
    let z := bezout L A logs is
    (z.1.gcd (logs i), z.2 ^ z.1.gcdA (logs i) * (A i) ^ z.1.gcdB (logs i))

/-- The actual generator selected by the coordinate system. -/
def recoverBase (L : ℕ) (A : I → K) (is : List I) (logs : I → ℕ) : K :=
  (bezout L A logs is).2

theorem bezout_spec {A : I → K} {g : K} {logs : I → ℕ} (hL : 0 < L)
    (hg : g^L = 1) (hlogs : ∀ i, g^logs i = A i) (is : List I) :
    let z := bezout L A logs is
    z.2 = g^z.1 ∧ z.1 ∣ L ∧ ∀ i ∈ is, z.1 ∣ logs i := by
  induction is with
  | nil => simp [bezout,hg]
  | cons i is ih =>
    let z := bezout L A logs is
    have he : z.2 = g ^ z.1 := ih.1
    have hd : z.1 ∣ L := ih.2.1
    have hl : ∀ j ∈ is, z.1 ∣ logs j := ih.2.2
    have hne := PrimePower.period_nonzero hL hg
    refine ⟨?_, (Nat.gcd_dvd_left _ _).trans hd, ?_⟩
    · change z.2 ^ z.1.gcdA (logs i) * (A i) ^ z.1.gcdB (logs i) =
        g ^ z.1.gcd (logs i)
      rw [he, ← hlogs, ← zpow_natCast g z.1, ← zpow_natCast g (logs i),
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hne, ← Nat.gcd_eq_gcd_ab, zpow_natCast]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.gcd_dvd_right _ _
      · exact (Nat.gcd_dvd_left _ _).trans (hl j hj)

/-- Faithfulness makes every common factor of the logs and L equal to one. -/
theorem recoverBase_correct {A : I → K} {g : K} {logs : I → ℕ} (hL : 0 < L)
    (hg : g^L = 1) (hlogs : ∀ i, g^logs i = A i)
    (is : List I) (cover : ∀ i, i ∈ is) (hf : PrimePower.Faithful A L) :
    recoverBase L A is logs = g := by
  let z := bezout L A logs is
  obtain ⟨he,hd,hl⟩ := bezout_spec hL hg hlogs is
  change z.1 ∣ L at hd
  have hq : L ∣ L/z.1 := by
    apply hf
    intro i
    obtain ⟨r,hr⟩ : z.1 ∣ logs i := hl i (cover i)
    rw [← hlogs,hr,pow_mul,pow_right_comm,← pow_mul g,Nat.mul_div_cancel' hd,hg,one_pow]
  have hn : 0 < L/z.1 := Nat.div_pos (Nat.le_of_dvd hL hd)
    (Nat.pos_of_dvd_of_pos hd hL)
  have hone : z.1 = 1 := by
    apply Nat.eq_one_of_dvd_one
    apply Nat.dvd_of_mul_dvd_mul_left hn
    rw [Nat.mul_one, Nat.div_mul_cancel hd]
    exact hq
  change z.2 = g^z.1 at he
  change z.2 = g
  rw [he,hone,pow_one]

end BinaryHecke.Normalize
