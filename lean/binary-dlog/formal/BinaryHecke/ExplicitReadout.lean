import BinaryHecke.ExplicitComparison
import BinaryHecke.Residues

/-!
# Rational point readout by second differences

The value of Fⱼ at O is 1. At U and -U, its product is the ratio of
the horizontal factors with indices j, j+2 and twice j+1. The product
and an arithmetic Frobenius action at a regular point are the geometric
inputs to this file. The logarithmic consequence is an equality with
the actual upper inertia entry, including its sign.
-/

namespace BinaryHecke.Explicit

open Dihedral DihedralGroup GaloisBound Cocycle Residues

variable {d q m : ℕ} [NeZero d] {R K E G V J : Type*} [CommRing R] [CommGroup K]
  [AddCommGroup E] [Group G] [TopologicalSpace G] [CommGroup V]
  [MulDistribMulAction G V] {π : G →* DihedralGroup d} {z : G} {v u : Rˣ}

section Ratio

variable {L : K → R}

theorem weighted_logs (hL : ∀ x y, L (x*y) = L x + L y)
    (hq : v.val = (q:R)) (x : K) :
    weighted v (fun j : ZMod d => L (x^(q^j.val))) = (d:R)*L x := by
  have step (j : ZMod d) : weight v j * L (x^(q^j.val)) = L x := by
    rw [log_pow hL, Nat.cast_pow, ← hq, ← Units.val_pow_eq_pow_val, weight, character,
      Units.inv_mul_cancel_left]
  rw [weighted]
  simp only [step, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- This is the divisor identity for the product at opposite points,
in multiplicative form with no logarithms. -/
def Ratio (q : ℕ) (test : {x : E // x ≠ 0} → K) (value : E → ZMod d → K) : Prop :=
  ∀ x : {x : E // x ≠ 0}, ∀ j : ZMod d,
    value x.val j * value (-x.val) j * ((test x)^(q^(j+1).val))^2 =
      (test x)^(q^j.val) * (test x)^(q^(j+2).val)

theorem pair_weighted {test : {x : E // x ≠ 0} → K} {value : E → ZMod d → K}
    (H : Ratio q test value) (hL : ∀ x y, L (x*y) = L x + L y)
    (hv : v^d = 1) (hq : v.val = (q:R)) (x : {x : E // x ≠ 0}) :
    weighted v (fun j => L (value x.val j)) + weighted v (fun j => L (value (-x.val) j)) =
      (1-v.val)^2 * ((d:R)*L (test x)) := by
  let a : ZMod d → R := fun j => L ((test x)^(q^j.val))
  have he (j : ZMod d) : L (value x.val j) + L (value (-x.val) j) =
      a j + a (j+2) - 2*a (j+1) := by
    have hm := congrArg L (H x j)
    rw [hL, hL, hL, log_pow hL _ 2, Nat.cast_two] at hm
    exact eq_sub_iff_add_eq.mpr hm
  rw [← weighted_add, ← weighted_logs hL hq (d := d) (test x)]
  exact (congrArg (weighted v) (funext he)).trans (second_diff hv a)

end Ratio

section Values

variable {S : Symbols π z v V} {F : E → G} {L : K → R}
  {test : {x : E // x ≠ 0} → K} {value : E → ZMod d → K}

/-- The Frobenius representative F is on the base curve, at the image
of the point in question. Its square is the quadratic-constant Frobenius.
The additive degree is normalized at this latter element. -/
structure Points (π : G →* DihedralGroup d) (z : G) (F : E → G) (δ : G → R) : Prop where
  exchange : ∀ x, π (F x) = sr 0
  continuous : IsLocallyConstant δ
  degree : ∀ g h, δ (g*h) = δ g + δ h
  inertia : δ z = 0
  unit : ∀ x, δ ((F x)^2) = 1

variable {δ : G → R}

omit [NeZero d] [AddCommGroup E] in
theorem Points.kernel (H : Points π z F δ) (x : E) : π ((F x)^2) = 1 := by
  rw [sq, map_mul, H.exchange, sr_mul_sr, sub_self, one_def]

omit [NeZero d] in
theorem Symbols.period_degree (S : Symbols π z v V) (g : G) : S.k (g^d) = 0 := by
  have he (i : ℕ) : S.k (g^i) = (i : ZMod d) * S.k g := by
    induction i with
    | zero =>
      have h := S.degree 1 1
      rw [one_mul] at h
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | succ i ih => rw [pow_succ, S.degree, ih, Nat.cast_succ, add_mul, one_mul]
  rw [he, ZMod.natCast_self, zero_mul]

omit [CommGroup K] [AddCommGroup E] in
theorem frobenius (P : Points π z F δ) (hd : d = 2*m)
    (hspec : ∀ x j, ((F x)^d) • S.t j = S.ζ (L (value x j)) * S.t j)
    (x : E) :
    (m:R)*S.χ ((F x)^2) = weighted v (fun j => L (value x j)) := by
  have hj : π ((F x)^d) = 1 := by
    rw [congrArg (fun n : ℕ => (F x)^n) hd, pow_mul, map_pow, P.kernel, one_pow]
  have he : S.c ((F x)^d) = fun j => L (value x j) := by
    funext j
    have h := S.roots _ hj j
    rw [hspec, S.period_degree, add_zero] at h
    exact S.injective (mul_right_cancel h.symm)
  rw [← S.additive.pow (P.kernel x), ← pow_mul, ← hd, Symbols.χ, he,
    S.period_degree, weight, character_zero, inv_one, Units.val_one, one_mul]

theorem pair_character (P : Points π z F δ) (hd : d = 2*m)
    (hm : IsUnit (m:R)) (hq : v.val = (q:R)) (hL : ∀ x y, L (x*y) = L x + L y)
    (hratio : Ratio q test value) (hstart : ∀ j, value 0 j = 1)
    (hspec : ∀ x j, ((F x)^d) • S.t j = S.ζ (L (value x j)) * S.t j)
    (x : {x : E // x ≠ 0}) :
    pairValue (fun y => S.χ ((F y)^2)) x.val = 2*(1-v.val)^2 * L (test x) := by
  have hzero : L 1 = 0 := by simpa using log_pow hL 1 0
  have hbase : S.χ ((F 0)^2) = 0 := by
    apply hm.mul_left_cancel
    rw [frobenius P hd hspec, mul_zero]
    simp [weighted,hstart,hzero]
  apply hm.mul_left_cancel
  rw [pairValue, hbase, mul_zero, sub_zero, mul_add, frobenius P hd hspec,
    frobenius P hd hspec, pair_weighted hratio hL S.period hq, hd, Nat.cast_mul, Nat.cast_two]
  ring

variable {p : ℕ} [Fintype J] {degree : G → ZMod p} {f : G}
  {hu : u^d = 1} {D : G → M R}

/-- The resulting ratio uses exactly the chosen upper inertia entry.
Only regular values and a root action for the explicit functions are
required. No character of a ray class group is an input. -/
theorem readout (S : Symbols π z (u^2) V) (P : Points π z F δ)
    (H : SplitOrigin π z ((F 0)^2) degree J)
    (hD : Deriv (inflate π u hu) D) (hc : IsLocallyConstant (coc (inflate π u hu) D))
    (hf : π f = r 2) (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hq : (u^2).val = (q:R)) (h4 : IsUnit ((q:R)^4-1)) (h2 : IsUnit (2:R))
    (hsmall : ∀ t : ℕ, 0 < t → t ≤ Fintype.card J → IsUnit (t:R))
    (hd : d = 2*m) (hm : IsUnit (m:R)) (hunit : IsUnit ((q:R)-1))
    (hL : ∀ x y, L (x*y) = L x + L y)
    (hratio : Ratio q test value) (hstart : ∀ j, value 0 j = 1)
    (hspec : ∀ x j, ((F x)^d) • S.t j = S.ζ (L (value x j)) * S.t j)
    (x : {x : E // x ≠ 0}) :
    pairValue (dtrace D ∘ F) x.val = 2 * upper (inflate π u hu) D z * L (test x) := by
  have he (y : E) : (1-(u^2).val)^2 * (dtrace D (F y) - dtrace D (F 0)) =
      upper (inflate π u hu) D z * (S.χ ((F y)^2) - S.χ ((F 0)^2)) := by
    have h := comparison S H hD hc hf hwild hq h4 h2 hsmall δ P.degree P.continuous
      P.inertia (P.unit 0) _ (P.kernel y)
    rw [P.unit, one_mul, one_mul, hD.upper_sq _ (Dihedral.transposition hu (P.exchange y)),
      hD.upper_sq _ (Dihedral.transposition hu (P.exchange 0))] at h
    exact h
  have he' : (1-(u^2).val)^2 * pairValue (dtrace D ∘ F) x.val =
      upper (inflate π u hu) D z * pairValue (fun y => S.χ ((F y)^2)) x.val := by
    simp only [pairValue, Function.comp_apply]
    linear_combination he x.val + he (-x.val)
  have hunit' : IsUnit (1-(u^2).val) := by rw [hq, ← neg_sub]; exact hunit.neg
  apply (hunit'.pow 2).mul_left_cancel
  rw [he', pair_character P hd hm hq hL hratio hstart hspec]
  ring

end Values
end BinaryHecke.Explicit
