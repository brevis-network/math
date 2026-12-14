import BinaryTwo.Basic
import BinaryHermite.Power

/-!
# Scaled powers in the two-polynomial system

The q-Frobenius orbit gives all conjugate linear factors. Their product
has base-field values, and a simultaneous shift multiplies the supplied
table by the corresponding power without changing the unknown scalar.
-/

namespace BinaryTwo.Power

open Polynomial BinaryLog.Radix BinaryHermite
open BinaryHermite.Power (orbit fixed_iterate orbit_next next frobenius_injective)

variable {K : Type*} [Field K] {d s x : ℕ} {β u z : K} {Ω : Finset K} {R : K → K}

theorem q_pow (p : Size d s) : ∃ k : ℕ, s*s=2^k := by
  obtain ⟨k,hk⟩ := p.spow
  exact ⟨k+k,by rw [hk,pow_add]⟩

theorem q_large (p : Size d s) : 1 < s*s := by
  have := p.hs
  have := p.hd
  exact lt_of_lt_of_le (show 1 < s by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem period_pos (p : Size d s) : 0 < (s*s)^d-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := p.hd; omega) (q_large p))

theorem not_fixed (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β)) :
    β^(s*s) ≠ β := by
  intro he
  have := p.hd
  have hh : (⟨1,by omega⟩ : Fin d) = ⟨0,by omega⟩ := hinj (by simpa [orbit] using he)
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val hh)

theorem beta_ne (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β)) : β ≠ 0 := by
  intro he
  apply not_fixed p hinj
  rw [he,zero_pow (by have := q_large p; omega : s*s ≠ 0)]

theorem orbit_nz (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β))
    (i : Fin d) : orbit (s*s) d β i ≠ 0 :=
  pow_ne_zero _ (beta_ne p hinj)

theorem next_bijective (d : ℕ) : Function.Bijective (next : Fin d → Fin d) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j he
  have hc : i.val+1 ≡ j.val+1 [MOD d] := congrArg Fin.val he
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hc).eq_of_lt_of_lt i.isLt j.isLt)

/-- A whole q-Frobenius step only permutes the factors. -/
theorem F_conjugate {q : ℕ} (hβ : β^(q^d)=β) :
    F (fun i => orbit q d β i ^ q) = F (orbit q d β) := by
  apply Fintype.prod_bijective next (next_bijective d)
  intro i
  exact congrArg factor (orbit_next hβ i)

variable [CharP K 2]

theorem orbit_power_injective (p : Size d s)
    (hinj : Function.Injective (orbit (s*s) d β)) :
    Function.Injective (fun i => (orbit (s*s) d β i)^s) :=
  (frobenius_injective p.spow).comp hinj

theorem conjugate_eval (p : Size d s) (β : K) (i : ℕ) (hz : z^(s*s)=z) :
    (1+β*z)^((s*s)^i) = 1+β^((s*s)^i)*z := by
  obtain ⟨k,hk⟩ := q_pow p
  have he : (s*s)^i = 2^(k*i) := by rw [hk,pow_mul]
  rw [he,add_pow_char_pow,one_pow,mul_pow,← he,fixed_iterate hz]

theorem factor_eval (p : Size d s) (β : K) (i : Fin d) (hz : z^(s*s)=z) :
    (factor (orbit (s*s) d β i)).eval z = (1+β*z)^((s*s)^i.val) := by
  rw [conjugate_eval p β _ hz,factor,eval_add,eval_one,eval_mul,eval_C,eval_X]
  rfl

theorem base_nz (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β))
    (hz : z^(s*s)=z) : 1+β*z ≠ 0 := by
  intro he
  have hn : z ≠ 0 := by intro hz0; simp [hz0] at he
  have hq := conjugate_eval p β 1 hz
  rw [pow_one,he,zero_pow (by have := q_large p; omega : s*s ≠ 0)] at hq
  exact not_fixed p hinj (mul_right_cancel₀ hn (add_left_cancel (hq.symm.trans he.symm)))

theorem eval_nz (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β))
    (i : Fin d) (hz : z^(s*s)=z) : (factor (orbit (s*s) d β i)).eval z ≠ 0 := by
  rw [factor_eval p β i hz]
  exact pow_ne_zero _ (base_nz p hinj hz)

theorem period (p : Size d s) (hβ : β^((s*s)^d)=β)
    (hinj : Function.Injective (orbit (s*s) d β)) (hz : z^(s*s)=z) :
    (1+β*z)^((s*s)^d-1) = 1 := by
  apply mul_right_cancel₀ (base_nz p hinj hz)
  have he : 1 ≤ (s*s)^d := by have := period_pos p; omega
  rw [one_mul,← pow_succ,Nat.sub_add_cancel he,conjugate_eval p β _ hz,hβ]

private theorem F_power {m : ℕ} (hm : ∃ k : ℕ, m=2^k) (b : Fin d → K) (z : K) :
    (F (fun i => b i ^ m)).eval (z^m) = (F b).eval z ^ m := by
  obtain ⟨k,rfl⟩ := hm
  rw [F,F,eval_prod,eval_prod,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [factor,eval_add,eval_one,eval_mul,eval_C,eval_X,add_pow_char_pow,one_pow,mul_pow]

theorem F_eval_pow (p : Size d s) (b : Fin d → K) (z : K) :
    (F (fun i => b i ^ s)).eval (z^s) = (F b).eval z ^ s :=
  F_power p.spow b z

theorem F_fixed (p : Size d s) (hβ : β^((s*s)^d)=β) (hz : z^(s*s)=z) :
    (F (orbit (s*s) d β)).eval z ^ (s*s) = (F (orbit (s*s) d β)).eval z := by
  rw [← F_power (q_pow p),hz,F_conjugate hβ]

theorem F_ne (p : Size d s) (hinj : Function.Injective (orbit (s*s) d β)) (hz : z^(s*s)=z) :
    (F (orbit (s*s) d β)).eval z ≠ 0 := by
  rw [F,eval_prod,Finset.prod_ne_zero_iff]
  exact fun i _ => eval_nz p hinj i hz

theorem F_eval_twice (p : Size d s) (hβ : β^((s*s)^d)=β) (hz : z^(s*s)=z) :
    (F (fun i => orbit (s*s) d β i ^ s)).eval (z^s) ^ s =
      (F (orbit (s*s) d β)).eval z := by
  rw [F_eval_pow p,← pow_mul,F_fixed p hβ hz]

/-- Radix evaluation is a product of the conjugate factors. -/
theorem packed_eval (p : Size d s) (β u : K) (y : Fin d → ℕ) (hz : z^(s*s)=z) :
    (actual (orbit (s*s) d β) y u).eval z = u*(1+β*z)^pack (s*s) y := by
  rw [actual,eval_mul,eval_C,powers,eval_prod,pack,← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_pow,factor_eval p β i hz,pow_mul]

theorem actual_eval (p : Size d s) (β u : K) (hx : x < (s*s)^d-1) (hz : z^(s*s)=z) :
    (actual (orbit (s*s) d β) (unpack (s*s) d x) u).eval z = u*(1+β*z)^x := by
  rw [packed_eval p β u _ hz,pack_unpacked (by omega : x < (s*s)^d)]

theorem actual_value (p : Size d s) (hx : x < (s*s)^d-1) (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hR : ∀ z ∈ Ω, R z = u*(1+β*z)^x) :
    ∀ z ∈ Ω, R z = (actual (orbit (s*s) d β) (unpack (s*s) d x) u).eval z := by
  intro z hz
  rw [hR z hz,actual_eval p β u hx (hΩ z hz)]

theorem add_actual (p : Size d s) (hβ : β^((s*s)^d)=β)
    (hinj : Function.Injective (orbit (s*s) d β)) (u : K) (x t : ℕ) (hz : z^(s*s)=z) :
    (actual (orbit (s*s) d β) (unpack (s*s) d ((x+t)%((s*s)^d-1))) u).eval z =
      u*(1+β*z)^x * (1+β*z)^t := by
  rw [actual_eval p β u (Nat.mod_lt _ (period_pos p)) hz,
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (period p hβ hinj hz),pow_add,mul_assoc]

/-- The scale of the table is unchanged by a simultaneous shift. -/
theorem shifted_value (p : Size d s) (hβ : β^((s*s)^d)=β)
    (hinj : Function.Injective (orbit (s*s) d β)) (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hR : ∀ z ∈ Ω, R z = u*(1+β*z)^x) (t : ℕ) :
    ∀ z ∈ Ω, R z * (1+β*z)^t =
      (actual (orbit (s*s) d β) (unpack (s*s) d ((x+t)%((s*s)^d-1))) u).eval z := by
  intro z hz
  rw [hR z hz,add_actual p hβ hinj u x t (hΩ z hz)]

theorem shifted_table (p : Size d s) (hβ : β^((s*s)^d)=β)
    (hinj : Function.Injective (orbit (s*s) d β)) (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hR : ∀ z ∈ Ω, R z = u*(1+β*z)^x) (t : ℕ) :
    ∀ z ∈ Ω, R z * (1+β*z)^t = u*(1+β*z)^((x+t)%((s*s)^d-1)) := by
  intro z hz
  rw [shifted_value p hβ hinj hΩ hR t z hz,
    actual_eval p β u (Nat.mod_lt _ (period_pos p)) (hΩ z hz)]

end BinaryTwo.Power
