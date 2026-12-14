import BinaryCircle.PlaneBasic

/-!
# Splitting the plane form

For a nondegenerate form, two polynomial identities imply divisibility
by the separable field polynomial. For a degenerate form, completing the
norm yields a single projective point of full multiplicity.
-/

namespace BinaryCircle.Plane.Form

open Polynomial Finset

variable {q : ℕ} {K : Type*} [Field K] (B : Form q K)

theorem trace_disc (he : B.e = 0) (ht : B.t ≠ 0) : B.disc ≠ 0 := by
  rw [disc,he,zero_mul,zero_add]
  exact pow_ne_zero _ ht

theorem degree_le (hq : 1 < q) : B.poly.natDegree ≤ q+1 := by
  by_cases he : B.e = 0
  · by_cases ht : B.t = 0
    · rw [B.poly_constant he ht hq,natDegree_C]
      omega
    · rw [B.degree_trace hq he ht]
      omega
  · rw [B.degree_full hq he]

theorem infinity [DecidableEq K] (hq : 1 < q) :
    B.mult none = q+1-B.poly.natDegree := by
  by_cases he : B.e = 0
  · by_cases ht : B.t = 0
    · rw [B.poly_constant he ht hq,natDegree_C]
      simp [mult,eval,disc,he,ht]
    · rw [B.degree_trace hq he ht,B.simple (B.trace_disc he ht)]
      simp [eval,he]
  · rw [B.degree_full hq he]
    simp [mult,eval,he]

variable [CharP K 2]

/-- Relation of the dehomogenized form with the product of conjugate
linear factors. -/
theorem complete :
    C B.e * B.poly = (C B.e * X + C (B.t^q)) * (C B.e * X^q + C B.t) + C B.disc := by
  rw [poly,disc,← CharTwo.sub_eq_add (B.e*B.f) (B.t^(q+1)),map_sub,map_mul,pow_succ,pow_succ,
    map_mul]
  ring

theorem frobenius_identity (hp : ∃ n : ℕ, q = 2^n) (ht : (B.t^q)^q = B.t) :
    B.poly^q - B.poly = (C B.e*X^q+C B.t)*(X^(q^2)-X) := by
  have hx : ((X:K[X])^q)^q = X^(q^2) := by rw [← pow_mul,sq]
  simp only [poly,pow_succ (X:K[X]) q,Plane.add_pow hp,mul_pow,← map_pow,
    B.e_fixed,B.f_fixed,ht,hx]
  ring

/-- The statement works over any characteristic-two field containing
the coefficients. -/
theorem poly_dvd (hp : ∃ n : ℕ, q = 2^n) (ht : (B.t^q)^q = B.t) (hd : B.disc ≠ 0) :
    B.poly ∣ X^(q^2)-X := by
  let Z : K[X] := X^(q^2)-X
  have hq : q ≠ 0 := by obtain ⟨n,rfl⟩ := hp; exact pow_ne_zero _ (by decide)
  have hu : B.poly ∣ (C B.e*X^q+C B.t)*Z := by
    rw [show Z = X^(q^2)-X from rfl,← B.frobenius_identity hp ht]
    exact dvd_sub (dvd_pow_self _ hq) (dvd_refl _)
  have hv : B.poly ∣ C B.e * B.poly * Z :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [B.complete,add_mul,mul_assoc] at hv
  have hw : B.poly ∣ C B.disc * Z :=
    (dvd_add_right (dvd_mul_of_dvd_right hu (C B.e * X + C (B.t^q)))).mp hv
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)).dvd_mul_left.mp hw

def centre : K := B.t^q / B.e

theorem degenerate_poly (hp : ∃ n : ℕ, q = 2^n) (ht : (B.t^q)^q = B.t)
    (hd : B.disc = 0) (he : B.e ≠ 0) :
    B.poly = C B.e * (X - C B.centre)^(q+1) := by
  have ht' : (C B.e * X + C (B.t^q))^q = C B.e * X^q + C B.t := by
    rw [Plane.add_pow hp,mul_pow,← map_pow,← map_pow,B.e_fixed,ht]
  have hf : C B.e * X + C (B.t^q) = C B.e * (X-C B.centre) := by
    rw [CharTwo.sub_eq_add,mul_add,← map_mul,centre,mul_div_cancel₀ _ he]
  apply mul_left_cancel₀ (C_ne_zero.mpr he)
  rw [B.complete,hd,map_zero,add_zero,← ht',← pow_succ',hf,mul_pow,
    pow_succ (C B.e) q,← map_pow,B.e_fixed,mul_assoc]

theorem degenerate_root (hp : ∃ n : ℕ, q = 2^n) (ht : (B.t^q)^q = B.t)
    (hd : B.disc = 0) (he : B.e ≠ 0) (x : K) :
    B.eval (some x) = 0 ↔ x = B.centre := by
  rw [← B.eval_poly,B.degenerate_poly hp ht hd he]
  simp [he,sub_eq_zero]

variable [Fintype K]

theorem splits (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) : B.poly.Splits := by
  have ht := pow_twice hK B.t
  by_cases hd : B.disc = 0
  · by_cases he : B.e = 0
    · have hz : B.t = 0 := by_contra fun h => B.trace_disc he h hd
      rw [B.poly_constant he hz hq]
      exact Splits.C _
    · rw [B.degenerate_poly hp ht hd he]
      exact (Splits.C _).mul ((Splits.X_sub_C _).pow _)
  · have hs : (X^(q^2)-X : K[X]).Splits := by
      rw [← hK,← Nat.card_eq_fintype_card]
      exact splits_X_pow_nat_card_sub_X
    have hq' := Fintype.one_lt_card (α := K)
    rw [hK] at hq'
    exact hs.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero K hq') (B.poly_dvd hp ht hd)

variable [DecidableEq K]

theorem simple_finite (hp : ∃ n : ℕ, q = 2^n) (hK : Fintype.card K = q^2)
    (hd : B.disc ≠ 0) (x : K) : B.poly.rootMultiplicity x ≤ 1 := by
  have hdiv := B.poly_dvd hp (pow_twice hK B.t) hd
  rw [← hK] at hdiv
  have hle := Polynomial.roots.le_of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) hdiv
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  rw [← count_roots]
  exact (Multiset.count_le_of_le x hle).trans
    (Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr (Finset.mem_univ x))).le

/-- Each finite entry of the computed multiplicity map is the actual
algebraic root multiplicity. -/
theorem finite (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (x : K) :
    B.mult (some x) = B.poly.rootMultiplicity x := by
  have ht := pow_twice hK B.t
  by_cases hz : B.eval (some x) = 0
  · have hr : B.poly.IsRoot x := (B.eval_poly x).trans hz
    have hl := (rootMultiplicity_pos (B.poly_ne_zero hq)).mpr hr
    rw [mult,if_pos hz]
    split
    next hd =>
      have he : B.e ≠ 0 := by
        intro he
        have hu : B.t = 0 := by_contra fun h => B.trace_disc he h hd
        rw [B.poly_constant he hu hq,rootMultiplicity_C] at hl
        omega
      have hx := (B.degenerate_root hp ht hd he x).mp hz
      have hn := B.poly_ne_zero hq
      rw [B.degenerate_poly hp ht hd he] at hn ⊢
      rw [rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,hx,rootMultiplicity_X_sub_C_pow]
    next hd => exact Nat.le_antisymm hl (B.simple_finite hp hK hd x)
  · rw [mult,if_neg hz]
    exact (rootMultiplicity_eq_zero (fun he => hz ((B.eval_poly x).symm.trans he))).symm

theorem total (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) : (∑ x, B.mult x) = q+1 := by
  have hh := Multiset.sum_count_eq_card (m := B.poly.roots) (s := Finset.univ)
    (fun x _ => Finset.mem_univ x)
  simp only [count_roots] at hh
  rw [Fintype.sum_option,B.infinity hq]
  simp only [B.finite hq hp hK]
  rw [hh,splits_iff_card_roots.mp (B.splits hq hp hK),Nat.sub_add_cancel (B.degree_le hq)]

theorem card (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (hd : B.disc ≠ 0) :
    #{x | B.eval x = 0} = q+1 := by
  have ht := B.total hq hp hK
  simp only [B.simple hd,sum_boole,Nat.cast_id] at ht
  exact ht

end BinaryCircle.Plane.Form
