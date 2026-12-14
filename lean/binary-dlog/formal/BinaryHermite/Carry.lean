import BinaryLog.Radix
import Mathlib.Data.Nat.ModEq

/-!
# Simultaneous shifts of cyclic high digits

The radix is q = rQ. For r > 1 the carry at weight r qⁱ is a single bit,
even for an isolated shift by Q at the most significant place. The
simultaneous bound also handles r = 1 and a second end correction.
-/

namespace BinaryHermite.Carry

open BinaryLog.Radix

variable {q r Q d x y h : ℕ}

/-- Center the shift chosen at each position. -/
def w (Q : ℕ) (v : Fin d → ℕ) (i : Fin d) : ℕ := (v i + Q/2) % Q

/-- The whole mask applied to the unknown exponent. -/
def t (q r Q : ℕ) (v : Fin d → ℕ) : ℕ := pack q (fun i => r * w Q v i)

theorem w_lt (hQ : 0 < Q) (v : Fin d → ℕ) (i : Fin d) : w Q v i < Q :=
  Nat.mod_lt _ hQ

theorem digit_lt (hq : q = r*Q) (hr : 0 < r) (hQ : 0 < Q)
    (v : Fin d → ℕ) (i : Fin d) : r * w Q v i < q := by
  rw [hq]
  exact Nat.mul_lt_mul_of_pos_left (w_lt hQ v i) hr

theorem t_lt (hq : q = r*Q) (hr : 0 < r) (hQ : 0 < Q) (v : Fin d → ℕ) :
    t q r Q v < q^d :=
  pack_lt (by rw [hq]; exact Nat.mul_pos hr hQ) _ (digit_lt hq hr hQ v)

/-- Allow equality at the upper bound, needed when the isolated shift
is Q and the place is the last one. -/
theorem wrap_le {B : ℕ} (hx : x < B-1) (hy : y ≤ B) (hs : x+y < 2*(B-1)) :
    (x+y+(if B-1 ≤ x+y then 1 else 0)) % B = (x+y) % (B-1) := by
  rcases lt_or_eq_of_le hy with h | rfl
  · exact wrap_eq hx h
  rw [if_pos (by omega), Nat.mod_eq_sub_mod (show x+y+1 ≥ y by omega),
    Nat.mod_eq_sub_mod (show x+y ≥ y-1 by omega)]
  rw [Nat.mod_eq_of_lt (show x+y+1-y < y by omega),
    Nat.mod_eq_of_lt (show x+y-(y-1) < y-1 by omega)]
  omega

theorem high_div (hq : q = r*Q) (i : Fin d) :
    unpack q d x i / r = x / (q^i.val*r) % Q := by
  unfold unpack
  rw [hq, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

/-- A second end-around correction is only needed at equality with
twice the group order. In that case the reduced sum vanishes. -/
private theorem end_carry {B L : ℕ} (hL : 0 < L) (hx : x < B-1) (hy : y ≤ B) :
    ∃ a c : ℕ, c ≤ 2 ∧ (c ≤ 1 ∨ (y = B ∧ (x+y) % (B-1) = 0)) ∧
      (x+y+a) % B = (x+y) % (B-1) ∧ (x+y+a)/L = x/L + y/L + c := by
  by_cases hs : x+y < 2*(B-1)
  · let a := if B-1 ≤ x+y then 1 else 0
    have ha : a ≤ 1 := by unfold a; split <;> omega
    obtain ⟨c, hc, heq⟩ := quotient_carry x y L a hL ha
    exact ⟨a, c, by omega, .inl hc, wrap_le hx hy hs, heq⟩
  have hxy : x+y = 2*(B-1) := by omega
  have hxy' : x+y+2 = 2*B := by omega
  have hzero : (x+y) % (B-1) = 0 := by rw [hxy, Nat.mul_mod_left]
  obtain ⟨c, hc, heq⟩ := quotient_carry x y L 1 hL le_rfl
  obtain ⟨b, hb, heq'⟩ := quotient_carry (x+y+1) 0 L 1 hL le_rfl
  simp only [Nat.add_zero, Nat.zero_div] at heq'
  refine ⟨2, c+b, by omega, .inr ⟨by omega, hzero⟩, ?_, ?_⟩
  · rw [hzero, hxy', Nat.mul_mod_left]
  · rw [show x+y+2=x+y+1+1 by omega, heq', heq, Nat.add_assoc]

/-- Read the carry at weight r qⁱ, including any carry through the low
part. The ordinary case has a single bit of uncertainty. -/
theorem high_carry (hq : q = r*Q) (hr : 0 < r) (hQ : 0 < Q)
    (hx : x < q^d-1) (hy : y ≤ q^d) (i : Fin d) :
    ∃ c : ℕ, c ≤ 2 ∧ (c ≤ 1 ∨ (y = q^d ∧ (x+y) % (q^d-1) = 0)) ∧
      unpack q d ((x+y) % (q^d-1)) i / r =
        (unpack q d x i / r + unpack q d y i / r + c) % Q := by
  have hq' : 0 < q := by rw [hq]; exact Nat.mul_pos hr hQ
  obtain ⟨a, c, hc, hc', ha, heq⟩ :=
    end_carry (L:=q^i.val*r) (by positivity) hx hy
  have hw : unpack q d ((x+y) % (q^d-1)) = unpack q d (x+y+a) := by
    rw [← ha]
    exact unpack_mod _ _ _
  refine ⟨c, hc, hc', ?_⟩
  rw [hw, high_div hq, high_div hq, high_div hq, heq]
  exact (((Nat.mod_modEq _ Q).add (Nat.mod_modEq _ Q)).add_right c).symm

theorem single_carry (hq : q = r*Q) (hr : 0 < r) (hQ : 0 < Q)
    (hx : x < q^d-1) (i : Fin d) {v : ℕ} (hv : v ≤ Q) :
    ∃ c : ℕ, c ≤ 2 ∧
      (c ≤ 1 ∨ unpack q d ((x+r*v*q^i.val) % (q^d-1)) i / r = 0) ∧
      unpack q d ((x+r*v*q^i.val) % (q^d-1)) i / r =
      (unpack q d x i / r + v + c) % Q := by
  have hq' : 0 < q := by rw [hq]; exact Nat.mul_pos hr hQ
  have hb : r*v*q^i.val ≤ q^d := by
    calc
      _ ≤ r*Q*q^i.val := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
      _ = q^(i.val+1) := by rw [← hq, pow_succ']
      _ ≤ q^d := Nat.pow_le_pow_right hq' i.isLt
  have hv' : unpack q d (r*v*q^i.val) i / r = v % Q := by
    rw [high_div hq, show r*v*q^i.val = (q^i.val*r)*v by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨c, hc, hc', heq⟩ := high_carry hq hr hQ hx hb i
  refine ⟨c, hc, hc'.imp_right (fun h => by simp [h.2, unpack]), ?_⟩
  rw [heq, hv']
  exact ((Nat.mod_modEq v Q).add_left _).add_right c

theorem mask_carry (hq : q = r*Q) (hr : 0 < r) (hQ : 0 < Q)
    (hx : x < q^d-1) (v : Fin d → ℕ) (i : Fin d) :
    ∃ c : ℕ, c ≤ 1 ∧ unpack q d ((x+t q r Q v) % (q^d-1)) i / r =
      (unpack q d x i / r + w Q v i + c) % Q := by
  have hq' : 0 < q := by rw [hq]; exact Nat.mul_pos hr hQ
  have hu : unpack q d (t q r Q v) i / r = w Q v i := by
    rw [t, unpack_pack hq' _ (digit_lt hq hr hQ v), Nat.mul_div_cancel_left _ hr]
  have ht := t_lt hq hr hQ v
  obtain ⟨c, _, hc, heq⟩ := high_carry hq hr hQ hx ht.le i
  exact ⟨c, hc.resolve_right (fun h => ht.ne h.1), by rw [heq, hu]⟩

/-- Centering moves either end interval away from the top, regardless
of the difference between the two incoming carries. -/
theorem center {a b c f : ℕ} (hh : 0 < h) (hQ : 26*h+4 ≤ Q)
    (ha : a < Q) (hb : b < Q) (hc : c ≤ 2) (hc' : c ≤ 1 ∨ a = 0) (hf : f ≤ 1)
    (hbad : a < 2 ∨ Q-13*h < a)
    (heq : b + c ≡ a + Q/2 + f [MOD Q]) :
    Q/2-13*h ≤ b ∧ b ≤ Q/2+2 ∧ b ≤ Q-13*h := by
  have hm : Q/2-13*h+1 ≤ (a+Q/2+f) % Q ∧ (a+Q/2+f) % Q ≤ Q/2+2 := by
    rcases hbad with h | h
    · rw [Nat.mod_eq_of_lt (show a+Q/2+f < Q by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (show a+Q/2+f ≥ Q by omega),
        Nat.mod_eq_of_lt (show a+Q/2+f-Q < Q by omega)]
      omega
  change (b+c) % Q = (a+Q/2+f) % Q at heq
  have hsmall : b+c < Q := by
    by_contra! hn
    rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (show b+c-Q < Q by omega)] at heq
    omega
  rw [Nat.mod_eq_of_lt hsmall] at heq
  rcases hc' with h | rfl
  · omega
  · rw [Nat.mod_eq_of_lt (show 0+Q/2+f < Q by omega)] at heq
    omega

private theorem compare_masks (z v c f Q : ℕ) :
    (z + (v+Q/2)%Q + f)%Q + c ≡ (z+v+c)%Q + Q/2 + f [MOD Q] := by
  calc
    _ ≡ z + (v+Q/2)%Q + f + c [MOD Q] := (Nat.mod_modEq _ _).add_right _
    _ ≡ z + (v+Q/2) + f + c [MOD Q] :=
      (((Nat.mod_modEq _ _).add_left _).add_right _).add_right _
    _ = z+v+c + Q/2 + f := by omega
    _ ≡ _ [MOD Q] := (((Nat.mod_modEq _ _).add_right _).add_right _).symm

theorem simultaneous_bounds (hq : q = r*Q) (hr : 0 < r) (hh : 0 < h)
    (hQ : 26*h+4 ≤ Q) (hx : x < q^d-1)
    (v : Fin d → ℕ) (hv : ∀ i, v i ≤ Q)
    (hbad : ∀ i, unpack q d ((x+r*v i*q^i.val) % (q^d-1)) i / r < 2 ∨
      Q-13*h < unpack q d ((x+r*v i*q^i.val) % (q^d-1)) i / r)
    (i : Fin d) :
    Q/2-13*h ≤ unpack q d ((x+t q r Q v) % (q^d-1)) i / r ∧
    unpack q d ((x+t q r Q v) % (q^d-1)) i / r ≤ Q/2+2 ∧
    unpack q d ((x+t q r Q v) % (q^d-1)) i / r ≤ Q-13*h := by
  have hQ' : 0 < Q := by omega
  obtain ⟨c, hc, hc', ha⟩ := single_carry hq hr hQ' hx i (hv i)
  obtain ⟨f, hf, hb⟩ := mask_carry hq hr hQ' hx v i
  refine center hh hQ (by rw [ha]; exact Nat.mod_lt _ hQ')
    (by rw [hb]; exact Nat.mod_lt _ hQ') hc hc' hf (hbad i) ?_
  rw [ha, hb, w]
  exact compare_masks _ _ _ _ _

theorem simultaneous (hq : q = r*Q) (hr : 0 < r) (hh : 0 < h)
    (hQ : 26*h+4 ≤ Q) (hx : x < q^d-1)
    (v : Fin d → ℕ) (hv : ∀ i, v i ≤ Q)
    (hbad : ∀ i, unpack q d ((x+r*v i*q^i.val) % (q^d-1)) i / r < 2 ∨
      Q-13*h < unpack q d ((x+r*v i*q^i.val) % (q^d-1)) i / r)
    (i : Fin d) :
    unpack q d ((x+t q r Q v) % (q^d-1)) i / r ≤ Q-13*h :=
  (simultaneous_bounds hq hr hh hQ hx v hv hbad i).2.2

/-- With a nontrivial low part even the exceptional isolated shift
has only a single bit of uncertainty in the high part. -/
theorem high_carry_bit (hq : q = r*Q) (hr : 1 < r) (hQ : 0 < Q)
    (hx : x < q^d-1) (hy : y ≤ q^d) (i : Fin d) :
    ∃ c : ℕ, c ≤ 1 ∧ unpack q d ((x+y) % (q^d-1)) i / r =
      (unpack q d x i / r + unpack q d y i / r + c) % Q := by
  have regular {z : ℕ} (hz : z < q^d) :
      ∃ c : ℕ, c ≤ 1 ∧ unpack q d ((x+z) % (q^d-1)) i / r =
        (unpack q d x i / r + unpack q d z i / r + c) % Q := by
    obtain ⟨c, _, hc, heq⟩ := high_carry hq (by omega) hQ hx hz.le i
    exact ⟨c, hc.resolve_right (fun h => hz.ne h.1), heq⟩
  rcases lt_or_eq_of_le hy with h | rfl
  · exact regular h
  have hq' : 0 < q := by rw [hq]; exact Nat.mul_pos (by omega) hQ
  have hB : 1 < q^i.val*r := hr.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have h₁ : unpack q d 1 i / r = 0 := by
    rw [high_div hq, Nat.div_eq_of_lt hB, Nat.zero_mod]
  have h₂ : unpack q d (q^d) i / r = 0 := by
    rw [← unpack_mod q d (q^d)]
    simp [unpack]
  have hmod : (x+q^d) % (q^d-1) = (x+1) % (q^d-1) := by
    rw [show x+q^d = x+1+(q^d-1) by omega, Nat.add_mod_right]
  rw [hmod, h₂, ← h₁]
  exact regular (by omega)

theorem t_lt_modulus (hq : q = r*Q) (hr : 1 < r) (hQ : 0 < Q)
    (hd : 0 < d) (v : Fin d → ℕ) : t q r Q v < q^d-1 := by
  have ht : r ∣ t q r Q v := by
    unfold t pack
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_mul_right r _) _
  have hdv : r ∣ q^d := by
    rw [hq]
    exact (dvd_mul_right r Q).trans (dvd_pow_self _ hd.ne')
  have hlt := t_lt hq (by omega) hQ v
  by_contra! hn
  have hu := Nat.dvd_sub hdv ht
  rw [show q^d - t q r Q v = 1 by omega, Nat.dvd_one] at hu
  omega

/-- Subtract a shift after reconstructing the shifted exponent. -/
theorem undo {N x t : ℕ} (hx : x < N) (ht : t ≤ N) :
    ((x+t) % N + (N-t)) % N = x := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le ht,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

end BinaryHermite.Carry
