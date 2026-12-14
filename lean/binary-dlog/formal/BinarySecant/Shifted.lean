import BinaryHermite.Normalize
import BinaryTwo.Fast

/-!
# Removing a common additive error with one power recovery

Given labels v(z) = a log(α+z) + b, subtract the label at one sample
z₀. Raise the known projected element (α+z₀)^(N/L) to each difference.
The resulting values are the common powers for exponent (N/L)t,
where t is the canonical representative of a log(α+z₀). Recovering this
exponent and dividing by N/L gives t and hence b. The recovery itself
works for every a, even when it is not a unit.
-/

namespace BinarySecant.Shifted

open BinaryHermite.Normalize (RecoverSpec shift_eq)
open BinaryKummer (Projection)
open BinaryTwo.Fast (power power_eq)

variable {K : Type*} [Field K] {N L : ℕ} {Ω : Finset K} {α z₀ : K}
  {recover : (K → K) → ℕ} {v : K → ZMod L} {a b : ZMod L}

/-- One shared base, followed by one binary power per sample. -/
def observations (α : K) (N : ℕ) (z₀ : K) (v : K → ZMod L) : K → K :=
  let x := power (α+z₀) (N/L)
  let v₀ := v z₀
  fun z => power x (v z-v₀).val

/-- The label of the anchor after removal of the additive constant. -/
def recoverOffset (α : K) (recover : (K → K) → ℕ) (N : ℕ) (z₀ : K) (v : K → ZMod L) : ℕ :=
  recover (observations α N z₀ v) / (N/L)

/-- The additive constant itself. -/
def bias (α : K) (recover : (K → K) → ℕ) (N : ℕ) (z₀ : K) (v : K → ZMod L) : ZMod L :=
  v z₀ - recoverOffset α recover N z₀ v

/-- Compute the adjustment once, then read any number of coordinates. -/
def normalize (α : K) (recover : (K → K) → ℕ) (N : ℕ) (z₀ : K) (v : K → ZMod L) :
    K → ZMod L :=
  let c := bias α recover N z₀ v
  fun z => v z-c

/-- Exchange the two inputs in a projected power. The hidden common
multiplier occurs symmetrically in the product of the exponents. -/
theorem exchange [NeZero L] (W : Projection K N L) (a : ZMod L)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x^(N/L))^(a*W.log y).val = (y^(N/L))^(a*W.log x).val := by
  rw [← W.value x hx,← W.value y hy,← pow_mul,← pow_mul]
  apply pow_eq_pow_of_modEq _ W.pow
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
  ring

theorem ratio_log (W : Projection K N L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    W.log x-W.log y = W.log (x/y) := by
  rw [sub_eq_iff_eq_add,← W.add _ _ (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

/-- The target multiplier is nonzero and independent of z. -/
theorem observation_eq [NeZero L] (W : Projection K N L)
    (hα : α ≠ 0) (h₀ : α+z₀ ≠ 0) (hv₀ : v z₀=a*W.log (α+z₀)+b)
    {z : K} (hn : α+z ≠ 0) (hv : v z=a*W.log (α+z)+b) :
    let e := N/L * (a*W.log (α+z₀)).val
    observations α N z₀ v z = (α/(α+z₀))^e * (1+α⁻¹*z)^e := by
  dsimp only [observations]
  rw [power_eq,power_eq,hv,hv₀,add_sub_add_right_eq_sub,← mul_sub,ratio_log W hn h₀,
    exchange W a h₀ (div_ne_zero hn h₀),← pow_mul,← mul_pow,div_mul_eq_mul_div,shift_eq hα]

section Recovery

variable (W : Projection K N L) (hN : 0 < N) (hd : L ∣ N)
  (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0) (hn : ∀ z ∈ Ω, α+z ≠ 0)
  (hz₀ : z₀ ∈ Ω) (hv : ∀ z ∈ Ω, v z = a * W.log (α+z) + b)
include hN hd hrec hα hn hz₀ hv

theorem recover_eq :
    recover (observations α N z₀ v) = N/L * (a*W.log (α+z₀)).val := by
  have hL := Nat.pos_of_dvd_of_pos hd hN
  let _ : NeZero L := ⟨hL.ne'⟩
  have hp : 0 < N/L := Nat.div_pos (Nat.le_of_dvd hN hd) hL
  let e := N/L * (a*W.log (α+z₀)).val
  have he : e < N := (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp).trans_eq
    (Nat.div_mul_cancel hd)
  apply hrec e he ((α/(α+z₀))^e) (pow_ne_zero _ (div_ne_zero hα (hn z₀ hz₀)))
  exact fun z hz => observation_eq W hα (hn z₀ hz₀) (hv z₀ hz₀) (hn z hz) (hv z hz)

theorem recoverOffset_eq :
    recoverOffset α recover N z₀ v = (a*W.log (α+z₀)).val := by
  have hp := Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.pos_of_dvd_of_pos hd hN)
  rw [recoverOffset,recover_eq W hN hd hrec hα hn hz₀ hv,Nat.mul_div_cancel_left _ hp]

theorem bias_eq : bias α recover N z₀ v = b := by
  let _ : NeZero L := ⟨(Nat.pos_of_dvd_of_pos hd hN).ne'⟩
  rw [bias,recoverOffset_eq W hN hd hrec hα hn hz₀ hv,ZMod.natCast_zmod_val,hv z₀ hz₀,
    add_sub_cancel_left]

theorem normalize_eq : ∀ z ∈ Ω, normalize α recover N z₀ v z = a * W.log (α+z) := by
  intro z hz
  simp only [normalize,bias_eq W hN hd hrec hα hn hz₀ hv,hv z hz,add_sub_cancel_right]

end Recovery
end BinarySecant.Shifted
