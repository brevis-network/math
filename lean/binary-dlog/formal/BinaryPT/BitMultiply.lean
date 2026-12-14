import BinaryPT.BitLoop
import BinaryPT.NatBounds
import BinaryPT.Pack

/-!
# Multiplication and exponentiation using verified arithmetic

Read the multiplier from the most significant bit down. With k bits
remaining, the second component is the contribution of all higher bits.
The remainder in the invariant is a mathematical description of the
state. Each transition uses only shifts, comparison, subtraction and
addition.
-/

namespace BinaryPT.BP

private def mulState (x y k : ℕ) : ℕ × ℕ :=
  let r := y % 2^k
  (r, x * (y - r))

private theorem mulState_init (x y : ℕ) : mulState x y y.size = (y, 0) := by
  simp only [mulState, Nat.mod_eq_of_lt (Nat.lt_size_self _), Nat.sub_self, Nat.mul_zero]

private theorem mulState_end (x y : ℕ) : (mulState x y 0).2 = x * y := by
  simp only [mulState, pow_zero, Nat.mod_one, Nat.sub_zero]

private theorem mulState_width (x y k : ℕ) :
    (encode (mulState x y k)).width ≤ x.size + y.size + y.size + 3 := by
  simp only [mulState, width_encode_prod, width_encode_nat]
  have h := size_mul_le x (y - y % 2^k)
  have hr := size_mod_le y (2^k)
  have hp := size_sub_le y (y % 2^k)
  omega

private theorem mulState_step (x y k : ℕ) :
    let s := mulState x y (k+1)
    (if 2^k ≤ s.1 then (s.1 - 2^k, s.2 + x * 2^k) else s) = mulState x y k := by
  let r := y % 2^(k+1)
  have hr : r < 2^k + 2^k := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have he : r % 2^k = y % 2^k := by
    apply Nat.mod_mod_of_dvd
    rw [pow_succ]
    exact dvd_mul_right _ _
  change (if 2^k ≤ r then (r - 2^k, x * (y-r) + x * 2^k) else (r, x * (y-r))) =
    (y % 2^k, x * (y - y % 2^k))
  rw [← he]
  split
  next h =>
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show r - 2^k < 2^k by omega), ← Nat.mul_add]
    have hy : r ≤ y := Nat.mod_le _ _
    rw [show y-r+2^k = y-(r-2^k) by omega]
  next h => rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

theorem nmul (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => x i * y i) := by
  let st := fun i (j : ℕ) => mulState (x i) (y i) ((y i).size - j)
  obtain ⟨k, hk⟩ := ((hx.bitSize.add hy.bitSize).add hy.bitSize).add (Small.const B 3)
  have h0 : BP B X (fun i => st i 0) := by
    apply (hy.pair (BP.const hx.base (0 : ℕ))).congr
    intro i
    unfold st
    rw [Nat.sub_zero, mulState_init]
  have hfinal : BP B X (fun i => st i (y i).size) := by
    refine hy.size.loop (A := fun _ _ => ℕ × ℕ) hy.bitSize st
      ⟨k, fun i _ _ => (mulState_width _ _ _).trans (hk i)⟩ h0 ?_
    intro J Y σ hs j hj hjp hu
    have h1 := BP.const hjp.base (1 : ℕ)
    have he := (hy.size.pull hs).nsub (hjp.nadd h1)
    have hsmall := (hy.bitSize.reindex σ).sub (fun t => j t + 1)
    have hp := (h1.shift he hsmall).congr
      (z := fun t => 2 ^ ((y (σ t)).size - (j t + 1))) (fun _ => one_mul _)
    have hq := (hx.pull hs).shift he hsmall
    have ht := (hu.fst.nsub hp).pair (hu.snd.nadd hq)
    apply ((hp.nle hu.fst).ite ht hu).congr
    intro t
    have h : (y (σ t)).size - j t = (y (σ t)).size - (j t + 1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [h]
    exact mulState_step _ _ _
  apply hfinal.snd.congr
  intro i
  unfold st
  rw [Nat.sub_self, mulState_end]

/-- With base zero or one, only the distinction between zero and
positive exponents matters. -/
private def rounds (x y : ℕ) :=
  if x ≤ 1 then (if y = 0 then 0 else 1) else y

private theorem rounds_le (x y : ℕ) : rounds x y ≤ (x^y).size + 1 := by
  unfold rounds
  split
  next _ => split <;> omega
  next h =>
    have hl := Nat.size_le_size (Nat.pow_le_pow_left (show 2 ≤ x by omega) y)
    rw [Nat.size_pow] at hl
    omega

private theorem rounds_pow (x y : ℕ) : x ^ rounds x y = x^y := by
  unfold rounds
  split
  next h =>
    split
    next hy => rw [hy]
    next hy =>
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · rw [pow_one, zero_pow hy]
      · rw [one_pow, one_pow]
  next _ => rfl

private theorem rounds_width (x y j : ℕ) (hj : j ≤ rounds x y) :
    (encode (x ^ j)).width ≤ (x ^ y).size + 2 := by
  rw [width_encode_nat]
  by_cases h : x ≤ 1
  · have hl := Nat.size_le_size (Nat.pow_le_pow_left h j)
    rw [one_pow, Nat.size_one] at hl
    omega
  · rw [rounds, if_neg h] at hj
    have hl := Nat.size_le_size (Nat.pow_le_pow_right (show 0 < x by omega) hj)
    omega

/-- The size of the result controls all powers along the run as well
as the number of multiplications. The bound is never supplied as data. -/
theorem npow (hx : BP B X x) (hy : BP B X y)
    (hs : Small B (fun i => (x i ^ y i).size)) : BP B X (fun i => x i ^ y i) := by
  have h1 := BP.const hx.base (1 : ℕ)
  have h0 := BP.const hx.base (0 : ℕ)
  have hn : BP B X (fun i => rounds (x i) (y i)) :=
    (hx.nle h1).ite ((hy.eq h0).ite h0 h1) hy
  have hs' : Small B (fun i => rounds (x i) (y i)) := hs.succ.mono fun _ => rounds_le _ _
  obtain ⟨k,hk⟩ := hs.add (Small.const B 2)
  refine (hn.loop (A := fun _ _ => ℕ) hs' (fun i j => x i ^ j)
    ⟨k, fun i j hj => (rounds_width _ _ j hj).trans (hk i)⟩ ?_ ?_).congr
      (fun _ => rounds_pow _ _)
  · exact h1.congr fun _ => (pow_zero _).symm
  · intro J Y σ h j _ _ hu
    exact (hu.nmul (hx.pull h)).congr fun _ => (pow_succ _ _).symm

end BinaryPT.BP
