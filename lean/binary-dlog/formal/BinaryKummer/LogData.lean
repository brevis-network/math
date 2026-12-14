import BinaryKummer.Polar
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# The logarithm equations in the quadratic Kummer model

An additive logarithm with values in a ring where `q²-1` is invertible
vanishes on the quadratic constants. An odd Frobenius orbit then gives
inversion on the unit circle. A single Frobenius step determines the
scaling character on every radial coordinate.
-/

namespace BinaryKummer.LogData

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R]
  {q : ℕ} {A : Circle F K U q} {c : Fˣ} {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}

theorem log_pow (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    {x : L} (hx : x ≠ 0) (n : ℕ) : log (x^n) = (n:R)*log x := by
  induction n with
  | zero =>
    have h := hadd 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact add_left_cancel (h.symm.trans (add_zero (log 1)).symm)
  | succ n ih =>
    rw [pow_succ,hadd _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem trivial_of_unit [Fintype K] (f : K →+* L) (hcard : Fintype.card K = q^2)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    (hunit : IsUnit ((q:R)^2-1)) (x : K) (hx : x ≠ 0) : log (f x) = 0 := by
  have h := log_pow hadd ((map_ne_zero f).mpr hx) (Fintype.card K)
  rw [← map_pow,FiniteField.pow_card,hcard,Nat.cast_pow] at h
  apply hunit.mul_left_cancel
  rw [mul_zero,sub_mul,one_mul,← h,sub_self]

theorem zero_theta (hθq : θ^q=(f (A.e c.val))^2*θ) (hθ : θ ≠ 0)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    (hunit : IsUnit ((q:R)^2-1)) (htriv : ∀ x : K, x ≠ 0 → log (f x)=0) :
    log θ = 0 := by
  have hn := Polar.unit_nz A c
  have h := log_pow hadd hθ q
  rw [hθq, hadd _ _ (pow_ne_zero _ ((map_ne_zero f).mpr hn)) hθ, ← map_pow,
    htriv _ (pow_ne_zero _ hn),zero_add] at h
  apply hunit.mul_left_cancel
  rw [mul_zero,sub_mul,one_mul,sq,mul_assoc,← h,← h,sub_self]

/-- Repeated Frobenius steps multiply a Kummer eigenvector by powers
of a scalar fixed by the same Frobenius. -/
theorem kummer_power {x y : L} (hx : x^q = y*x) (hy : y^q = y) (n : ℕ) :
    x^(q^n) = y^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,mul_pow,pow_right_comm,hy,hx,pow_succ,mul_assoc]

theorem unit_conj_odd (A : Circle F K U q) (v : U) {d : ℕ} (hd : Odd d) :
    (A.u v)^(q^d) = A.u v⁻¹ := by
  obtain ⟨m, rfl⟩ := hd
  have hfix : (A.u v) ^ (q^2) = A.u v := by
    rw [sq,pow_mul,A.conj,A.conj,inv_inv]
  have hiter : ∀ n : ℕ, (A.u v)^((q^2)^n) = A.u v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,hfix]
  rw [pow_succ, pow_mul q 2 m, pow_mul, hiter, A.conj]

/-- Since the scalar has order `q-1>2`, the Kummer root cannot be
defined over the constants of degree two. -/
theorem out_of_order [CharP L 2] (hq : 4 ≤ q) (hgen : orderOf (c^2) = q-1)
    (hθ : θ ≠ 0) [Fintype K] (hcard : Fintype.card K = q^2)
    (hpow : θ^(q^2)=(f (A.e ((c^2:Fˣ):F)))^2*θ) (x : K) :
    θ + f x ≠ 0 := by
  intro h
  have hf : θ^(q^2) = θ := by
    have hx := FiniteField.pow_card x
    rw [hcard] at hx
    rw [CharTwo.add_eq_zero.mp h,← map_pow,hx]
  have hd : (c^2:Fˣ)^2=1 := by
    rw [hf] at hpow
    have he := mul_right_cancel₀ hθ (hpow.symm.trans (one_mul θ).symm)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    apply A.e.injective
    apply f.injective
    rw [map_pow,map_pow,he,map_one,map_one]
  have hn := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one hd)
  omega

theorem generated [Fintype F] (hcard : Fintype.card F = q) (hq : 4 ≤ q)
    {g : Fˣ} (hgen : orderOf g = q-1) (t : Fˣ) : ∃ n : ℕ, g^n = t := by
  have hprim : IsPrimitiveRoot (g:F) (q-1) :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hgen)
  have ht := FiniteField.pow_card_sub_one_eq_one (t:F) t.ne_zero
  rw [hcard] at ht
  have : NeZero (q-1) := ⟨by omega⟩
  obtain ⟨n,_,hn⟩ := hprim.eq_pow_of_pow_eq_one ht
  exact ⟨n,Units.ext (by rw [Units.val_pow_eq_pow_val,hn])⟩

theorem theta_fixed (hgen : orderOf (c^2) = q-1)
    (hpow : ∀ n : ℕ, θ^(q^n)=(f (A.e ((c^2:Fˣ):F)))^n*θ) :
    θ^(q^(q-1))=θ := by
  have h := pow_orderOf_eq_one (c^2)
  rw [hgen] at h
  rw [hpow,← map_pow,← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one,map_one,one_mul]

theorem inv_of_log [CharP L 2] {m : ℕ} (hqm : q = 2^m) (hodd : Odd (q-1))
    (hfix : θ^(q^(q-1))=θ)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    (hout : ∀ x : K, θ + f x ≠ 0) (hε : ε=(q:R)^(q-1)) (v : U) :
    log (θ+f (A.u v⁻¹))=ε*log (θ+f (A.u v)) := by
  have h := log_pow hadd (hout (A.u v)) (q^(q-1))
  have hp : (θ + f (A.u v))^(q^(q-1)) =
      θ^(q^(q-1)) + (f (A.u v))^(q^(q-1)) := by
    rw [show q^(q-1) = 2^(m*(q-1)) by rw [pow_mul,← hqm],add_pow_char_pow]
  rw [hp,hfix,← map_pow,unit_conj_odd A v hodd,Nat.cast_pow,← hε] at h
  exact h

/-- One Frobenius step gives the recurrence in the radial coordinate. -/
theorem radial_step [CharP L 2] [Fintype F] [Fintype K] [Fintype U]
    (ha : Polar A) {m : ℕ} (hqm : q = 2^m) (g : Fˣ)
    (hθq : θ^q=f (A.e g.val)*θ)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    (hout : ∀ x : K, θ + f x ≠ 0)
    (htriv : ∀ x : K, x ≠ 0 → log (f x)=0) (t : Fˣ) (v : U) :
    (q:R)*log (θ + f (A.e (g*t).val * A.u v)) =
      log (θ + f (A.e t.val * A.u v⁻¹)) := by
  have he : (θ + f (A.e (g*t).val * A.u v))^q =
      f (A.e g.val) * (θ + f (A.e t.val * A.u v⁻¹)) := by
    have hs (x y : L) : (x+y)^q=x^q+y^q := by rw [hqm,add_pow_char_pow]
    rw [hs,hθq,← map_pow,mul_pow,ha.unit_conj,A.conj,Units.val_mul,map_mul,
      map_mul A.e,map_mul f,map_mul f,mul_assoc,mul_add]
  rw [← log_pow hadd (hout _),he,
    hadd _ _ ((map_ne_zero f).mpr (Polar.unit_nz A g)) (hout _),
    htriv _ (Polar.unit_nz A g),zero_add]

theorem scale_of_step [Fintype F] (hcard : Fintype.card F = q) (hq : 4 ≤ q)
    {g : Fˣ} (hgen : orderOf g = q-1)
    (hsq : ε^2=1) (hχ : χ (g:F)*(q:R)=ε)
    (hinv : ∀ v, log (θ + f (A.u v⁻¹)) = ε * log (θ + f (A.u v)))
    (hstep : ∀ (t : Fˣ) (v : U), (q:R)*log (θ + f (A.e (g*t).val * A.u v)) =
      log (θ + f (A.e t.val * A.u v⁻¹))) (t : Fˣ) (v : U) :
    log (θ + f (A.e t.val * A.u v)) = χ t.val * log (θ + f (A.u v)) := by
  have hcancel {x y : R} (h : (q:R)*x = (q:R)*y) : x=y := by
    have hx : ε * χ (g:F) * (q:R) = 1 := by rw [mul_assoc,hχ,← sq,hsq]
    calc
      x = ε * χ (g:F) * (q:R) * x := by rw [hx,one_mul]
      _ = y := by rw [mul_assoc,h,← mul_assoc,hx,one_mul]
  obtain ⟨n,rfl⟩ := generated hcard hq hgen t
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    apply hcancel
    rw [hstep,ih,hinv,Units.val_mul,map_mul,← hχ]
    ring

variable [Fintype F] [Fintype K] [Fintype U] [CharP F 2] [CharP L 2]

/-- Construct the log data directly from a multiplicative logarithm and
the scalar character conditions for the retained part of the group order. -/
theorem of_log (ha : Polar A) (hq : 4 ≤ q) (hodd : Odd (q-1))
    (hgen : orderOf (c^2) = q-1) (hθq : θ^q=(f (A.e c.val))^2*θ) (hθ : θ ≠ 0)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y)=log x+log y)
    (hunit : IsUnit ((q:R)^2-1)) (hε : ε=(q:R)^(q-1)) (hsq : ε^2=1)
    (hχ : χ ((c^2 : Fˣ):F)*(q:R)=ε) :
    LogData A c χ ε f θ log ∧ log θ=0 := by
  have hqg : θ^q=f (A.e ((c^2 : Fˣ):F))*θ := by
    rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hθq]
  have hf : f (A.e ((c^2 : Fˣ):F))^q = f (A.e ((c^2 : Fˣ):F)) := by
    rw [← map_pow,ha.unit_conj]
  have hpow := kummer_power hqg hf
  have hout := out_of_order hq hgen hθ ha.k_card (hpow 2)
  have htriv := trivial_of_unit f ha.k_card hadd hunit
  obtain ⟨m,_,hm⟩ := FiniteField.card F 2
  rw [ha.f_card] at hm
  have hfix := theta_fixed hgen hpow
  have hinv := inv_of_log (A := A) hm hodd hfix hadd hout hε
  have hstep := radial_step ha hm (c^2) hqg hadd hout htriv
  have hscale := scale_of_step ha.f_card hq hgen hsq hχ hinv hstep
  exact ⟨⟨hθq,hout,hadd,htriv,hscale,hinv⟩, zero_theta hθq hθ hadd hunit htriv⟩

end BinaryKummer.LogData
