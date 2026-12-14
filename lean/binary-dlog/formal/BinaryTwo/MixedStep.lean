import BinaryTwo.Basic
import Mathlib.Data.Nat.ModEq

/-!
# One exact integer step from two cyclic digit estimates

A representative v of a digit a has error in [0,e] modulo s. For
a jump by a factor b, the rounding error of the difference b v − v'
is between −e−b+1 and b e. The translated expression below therefore
recovers the next digit with an explicit carry correction as soon as
(b+1)e+b−1 < s. Only natural-number operations occur in the decoder.
-/

namespace BinaryTwo.Mixed

variable {s e a v w b N B x : ℕ}

/-- A one-sided estimate in the cyclic digit interval. -/
def Near (s e a v : ℕ) : Prop := v < s ∧ (v+s-a)%s ≤ e

/-- Translate the low multiplicity to the same error convention as the
high multiplicity. -/
def lowView (s e μ : ℕ) : ℕ := (s+e-(μ%s+1))%s

theorem near_high (ha : a < s) (ν : ℕ) (h : (ν+s-a)%s ≤ e) :
    Near s e a (ν%s) := by
  refine ⟨Nat.mod_lt _ (by omega),?_⟩
  rw [show ν%s+s-a = ν%s+(s-a) by omega, Nat.mod_add_mod,
    show ν+(s-a) = ν+s-a by omega]
  exact h

theorem near_low (ha : a < s) (μ : ℕ) (h : (μ+a+1)%s ≤ e) :
    Near s e a (lowView s e μ) := by
  have hs : 0 < s := by omega
  have hμ := Nat.mod_lt μ hs
  let δ := (μ+a+1)%s
  have he : lowView s e μ ≡ a+(e-δ) [MOD s] := by
    apply Nat.ModEq.add_right_cancel' (μ+1)
    have h₁ : lowView s e μ + (μ+1) ≡ e [MOD s] := by
      apply ((Nat.mod_modEq _ s).add ((Nat.mod_modEq μ s).symm.add_right 1)).trans
      rw [show s+e-(μ%s+1)+(μ%s+1) = s+e by omega]
      exact Nat.add_mod_left _ _
    have h₂ : a+(e-δ)+(μ+1) ≡ e [MOD s] := by
      rw [show a+(e-δ)+(μ+1) = μ+a+1+(e-δ) by omega]
      apply ((Nat.mod_modEq (μ+a+1) s).symm.add_right _).trans
      rw [Nat.add_sub_of_le h]
    exact h₁.trans h₂.symm
  refine ⟨Nat.mod_lt _ hs,?_⟩
  have hc : lowView s e μ + s - a ≡ e-δ [MOD s] := by
    apply Nat.ModEq.add_left_cancel' a
    rw [Nat.add_sub_of_le (by omega : a ≤ lowView s e μ + s)]
    exact (show lowView s e μ + s ≡ lowView s e μ [MOD s] from Nat.add_mod_right _ _).trans he
  exact hc.le.trans ((Nat.mod_le _ _).trans (Nat.sub_le _ _))

/-- The unobservable wrap count is used only in the proof. -/
def carry (s a v : ℕ) : ℕ := (a + (v+s-a)%s)/s

theorem lift_eq (ha : a < s) (hv : Near s e a v) :
    v + s * carry s a v = a + (v+s-a)%s := by
  have h : (a + (v+s-a)%s)%s = v := by
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : a ≤ v+s),
      Nat.add_mod_right, Nat.mod_eq_of_lt hv.1]
  have hs := Nat.mod_add_div (a + (v+s-a)%s) s
  rw [h] at hs
  exact hs

/-- Advancing the cyclic word by a factor b. The ordinary head digit
is x/B, where N = sB−1. -/
theorem advance (hB : 0 < B) (hN : N+1 = s*B) (hx : x < N) (hb : 0 < b) :
    ∃ c < b, b*(x/B)+c = ((b*x)%N)/B + s*((b*x)/N) := by
  let t := (b*x)/N
  have ht : t < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr
    (Nat.mul_lt_mul_of_pos_left hx hb)
  have hr : b*(x%B) + t < b*B := by
    have he := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (Nat.mod_lt x hB))
    rw [Nat.mul_succ] at he
    omega
  refine ⟨(b*(x%B)+t)/B, (Nat.div_lt_iff_lt_mul hB).mpr hr, ?_⟩
  calc
    _ = (B*(b*(x/B)) + (b*(x%B)+t))/B := (Nat.mul_add_div hB _ _).symm
    _ = (b*x+t)/B := by
      rw [mul_left_comm B b, ← add_assoc, ← mul_add, Nat.div_add_mod]
    _ = ((b*x)%N + B*(s*t))/B := by
      rw [← mul_assoc B, mul_comm B s, ← hN, add_mul, one_mul, ← add_assoc]
      exact congrArg (fun k => (k+t)/B) (Nat.mod_add_div (b*x) N).symm
    _ = _ := Nat.add_mul_div_left _ _ hB

/-- Read a chunk of digits. The extra offset b−1 cancels over a cycle. -/
def chunk (s e b v w : ℕ) : ℕ := (b*v+(b-1)*s+e+(b-1)-w)/s

theorem round (hb : 2 ≤ b) (hsize : (b+1)*e+(b-1) < s)
    {a' y c : ℕ} (ha : a < s) (ha' : a' < s)
    (hv : Near s e a v) (hw : Near s e a' w)
    (hc : c < b) (he : b*a+c = a'+s*y) :
    chunk s e b v w + b*carry s a v = b-1+y+carry s a' w := by
  let δ := (v+s-a)%s
  let ε := (w+s-a')%s
  have hδ : δ ≤ e := hv.2
  have hε : ε ≤ e := hw.2
  have h₁ : b*v+s*(b*carry s a v) = b*a+b*δ := by
    rw [mul_left_comm s b, ← mul_add, lift_eq ha hv, mul_add]
  have h₂ : w+s*carry s a' w = a'+ε := lift_eq ha' hw
  let E := b*δ + e + (b-1) - (ε+c)
  have hE : E < s := by
    have := Nat.mul_le_mul_left b hδ
    rw [add_mul, one_mul] at hsize
    dsimp [E]
    omega
  have hw' := hw.1
  have hs₀ : 0 < s := by omega
  have hoff := Nat.le_mul_of_pos_left s (show 0 < b-1 by omega)
  have eq : (b*v+(b-1)*s+e+(b-1)-w) + s*(b*carry s a v) =
      E + s*(b-1+y+carry s a' w) := by
    rw [mul_add s, mul_add s, mul_comm s (b-1)]
    dsimp [E]
    omega
  rw [chunk, ← Nat.add_mul_div_left _ _ hs₀, eq, Nat.add_mul_div_left _ _ hs₀,
    Nat.div_eq_of_lt hE, zero_add]

/-- Exact step, including wrap correction at both ends. -/
theorem step (hB : 0 < B) (hN : N+1 = s*B) (hx : x < N) (hb : 2 ≤ b)
    (hsize : (b+1)*e+(b-1) < s) (hv : Near s e (x/B) v)
    (hw : Near s e ((b*x%N)/B) w) :
    chunk s e b v w + b*carry s (x/B) v = b-1+b*x/N+carry s ((b*x%N)/B) w := by
  obtain ⟨c,hc,he⟩ := advance hB hN hx (show 0 < b by omega)
  have ha : x/B < s := (Nat.div_lt_iff_lt_mul hB).mpr (by omega)
  have ha' : (b*x%N)/B < s := (Nat.div_lt_iff_lt_mul hB).mpr
    (by have := Nat.mod_lt (b*x) (show 0 < N by omega); omega)
  exact round hb hsize ha ha' hv hw hc he

end BinaryTwo.Mixed
