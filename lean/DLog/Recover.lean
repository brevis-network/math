import DLog.FiniteField
import DLog.CRT

/-!
# From small-modulus residues to the least discrete logarithm

The height bound supplies the CRT gap for any list of at least `H + 2`
distinct primes. The count and the search use only a callback giving the
residue for a prefix and one small modulus.
-/

namespace DLog.Recover

open Finset DLog.FiniteField

variable {p d U : ℕ} {rs : List ℕ} {b : ℕ → ℕ → ℕ}

/-- The integer whose residues are supplied by the local computation. -/
def lift (g h : (ZMod p)ˣ) (d U : ℕ) : ℕ :=
  let B := radix p d
  liftedSum g h U d B (digit B) (digit B)

/-- Number of auxiliary primes prescribed by the height estimate. -/
def modulusCount (p d : ℕ) : ℕ :=
  height (Nat.clog 2 p) d (radix p d) + 2

/-- Fixed-point scale for a scan over `m` moduli. -/
def scale (m : ℕ) : ℕ := 2 ^ Nat.clog 2 (8 * m)

/-- Compute a single prefix count using the small residues and the inverse
of the multiplicative group order. -/
def count (p : ℕ) (rs : List ℕ) (b : ℕ → ℕ → ℕ) (U : ℕ) : ℕ :=
  let z := CRT.stream rs id (b U) (scale rs.length) p
  (((p - 1 : ℕ) : ZMod p)⁻¹ * (z : ZMod p)).val

/-- Full-prefix test followed by bisection when a solution exists. -/
def solve (p : ℕ) (rs : List ℕ) (b : ℕ → ℕ → ℕ) : Option ℕ :=
  FiniteField.solve p (count p rs b)

private theorem primes_pairwise (hr : ∀ r ∈ rs, Nat.Prime r) :
    Set.Pairwise (↑rs.toFinset : Set ℕ) Nat.Coprime :=
  fun _ hi _ hj hne => (Nat.coprime_primes (hr _ (List.mem_toFinset.mp hi))
    (hr _ (List.mem_toFinset.mp hj))).mpr hne

variable [Fact p.Prime] (g h : (ZMod p)ˣ)

/-- The two extra primes give the factor of four needed by the CRT correction. -/
theorem lift_gap (hd : 0 < d) (hU : U < p) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length) :
    4 * lift g h d U < ∏ r ∈ rs.toFinset, r := by
  let H := height (Nat.clog 2 p) d (radix p d)
  have hz : lift g h d U < 2 ^ H := (radix_lift g h hU hd).1
  calc
    4 * lift g h d U < 4 * 2 ^ H := Nat.mul_lt_mul_of_pos_left hz (by decide)
    _ = 2 ^ (H + 2) := by rw [pow_add, mul_comm]; rfl
    _ ≤ 2 ^ rs.length := Nat.pow_le_pow_right (by decide) hsize
    _ = 2 ^ rs.toFinset.card := by rw [List.toFinset_card_of_nodup hnd]
    _ ≤ ∏ r ∈ rs.toFinset, r :=
      pow_card_le_prod _ _ _ (fun r hm => (hr r (List.mem_toFinset.mp hm)).two_le)

/-- The scan requires the lifted integer only through its local congruences. -/
theorem stream_eq (hd : 0 < d) (hU : U < p) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length)
    (hb : ∀ r ∈ rs, b U r ≡ lift g h d U [MOD r]) :
    CRT.stream rs id (b U) (scale rs.length) p = lift g h d U % p :=
  CRT.stream_eq_mod p hnd (primes_pairwise hr) (lift_gap g h hd hU hnd hr hsize) hb
    (by unfold scale; positivity) (Nat.le_pow_clog (by decide) _)

/-- The result of normalization in the field is the exact natural count. -/
theorem count_eq (hd : 0 < d) (hU : U < p) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length)
    (hb : ∀ r ∈ rs, b U r ≡ lift g h d U [MOD r]) :
    count p rs b U = prefixCount g h U := by
  unfold count
  rw [stream_eq g h hd hU hnd hr hsize hb]
  dsimp only
  rw [ZMod.natCast_mod]
  exact (radix_lift g h hU hd).2.2.2

/-- From correct small-modulus residues on the allowed prefixes, the algorithm
decides subgroup membership and returns the least nonnegative solution. -/
theorem solve_correct (hd : 0 < d) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length)
    (hb : ∀ U < p, ∀ r ∈ rs, b U r ≡ lift g h d U [MOD r]) :
    match solve p rs b with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  FiniteField.solve_correct g h (count := count p rs b)
    (fun U hU => count_eq g h hd hU hnd hr hsize (hb U hU))

end DLog.Recover
