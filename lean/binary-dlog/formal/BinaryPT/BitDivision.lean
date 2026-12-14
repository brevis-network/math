import BinaryPT.BitLoop

/-!
# Division by descending binary shifts

A single scan computes both the quotient and remainder. With `j` bits
left to process, the state is the quotient and remainder for divisor
`y * 2^j`. Both components are bounded by the dividend. A zero divisor
always leaves the state at `(0,x)`.
-/

namespace BinaryPT.BP

private theorem div_start (x y : ℕ) :
    (0, x) = (x / (y * 2 ^ x.size), x % (y * 2 ^ x.size)) := by
  rcases Nat.eq_zero_or_pos y with rfl | h
  · simp
  · have hlt := (Nat.lt_size_self x).trans_le (Nat.le_mul_of_pos_left _ h)
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private def divStep (d : ℕ) (qr : ℕ × ℕ) : ℕ × ℕ :=
  if decide (0 < d) && decide (d ≤ qr.2) then (qr.1 + qr.1 + 1, qr.2 - d)
  else (qr.1 + qr.1, qr.2)

private theorem div_step (x d : ℕ) :
    divStep d (x / (d * 2), x % (d * 2)) = (x / d, x % d) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp [divStep]
  have hr := Nat.mod_lt x (Nat.mul_pos h (show 0 < 2 by decide))
  have he := Nat.mod_add_div x (d * 2)
  simp only [divStep, decide_eq_true h, Bool.true_and, decide_eq_true_eq]
  split
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique h, Nat.mul_add, Nat.mul_one, ← Nat.two_mul,
      ← Nat.mul_assoc]
    omega
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique h, ← Nat.two_mul, ← Nat.mul_assoc]
    omega

private theorem div_width (x d : ℕ) :
    (encode (x / d, x % d)).width ≤ (encode x).width + (encode x).width + 1 :=
  Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self x d)))
    (Nat.succ_le_succ (Nat.size_le_size (Nat.mod_le x d))))

private def divState (x y j : ℕ) : ℕ × ℕ :=
  let d := y * 2 ^ (x.size - j)
  (x / d, x % d)

private theorem divState_step (x y j : ℕ) (hj : j < x.size) :
    divStep (y * 2 ^ (x.size - (j + 1))) (divState x y j) = divState x y (j + 1) := by
  have hs : x.size - j = x.size - (j + 1) + 1 := by omega
  unfold divState
  rw [hs, pow_succ, ← Nat.mul_assoc]
  exact div_step _ _

private theorem divState_end (x y : ℕ) : divState x y x.size = (x / y, x % y) := by
  simp [divState]

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

/-- The operations used to produce the next digit are comparisons, additions
and one truncated subtraction. -/
private theorem divStep_verified {d : I → ℕ} {qr : I → ℕ × ℕ}
    (hd : BP B X d) (hs : BP B X qr) : BP B X (fun i => divStep (d i) (qr i)) := by
  have hb := ((BP.const hd.base (0 : ℕ)).nlt hd).band (hd.nle hs.snd)
  have hq := hs.fst.nadd hs.fst
  exact hb.bite ((hq.nadd (BP.const hd.base (1 : ℕ))).pair (hs.snd.nsub hd))
    (hq.pair hs.snd)

/-- One long division gives both results. No numerical bound on the values
of either operand is needed, only a polynomial bound on the binary widths. -/
theorem ndivMod (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i / y i, x i % y i)) := by
  let st := fun i => divState (x i) (y i)
  obtain ⟨k, hk⟩ := (hx.width.add hx.width).succ
  have h0 : BP B X (fun i => st i 0) :=
    ((BP.const hx.base (0 : ℕ)).pair hx).congr fun i => div_start (x i) (y i)
  refine (hx.size.loop (A := fun _ _ => ℕ × ℕ) hx.bitSize st
    ⟨k, fun i j _ => (div_width (x i) (y i * 2 ^ ((x i).size - j))).trans (hk i)⟩
    h0 ?_).congr fun i => divState_end (x i) (y i)
  intro J Y σ hs j hj hjp hst
  have he := (hx.size.pull hs).nsub (hjp.nadd (BP.const hjp.base (1 : ℕ)))
  have hb := (hx.bitSize.reindex σ).sub (fun t => j t + 1)
  have hd := (hy.pull hs).shift he hb
  exact (divStep_verified hd hst).congr fun t =>
    divState_step (x (σ t)) (y (σ t)) (j t) (hj t)

theorem ndiv (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i / y i) :=
  (hx.ndivMod hy).fst

theorem nmod (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i % y i) :=
  (hx.ndivMod hy).snd

end BinaryPT.BP
