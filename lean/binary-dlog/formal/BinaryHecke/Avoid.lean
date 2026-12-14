import BinaryHecke.Kloosterman
import BinaryHecke.Parameters
import BinaryKummer.FamilyModel

/-!
# Point counts exclude a coefficient in the quadratic subfield

The two possible twists contribute opposite signs. The lifting identity
for binary Kloosterman sums gives the forbidden form of both signs. The
bound on its square-root parameter follows from the chosen ambient
interval itself. No second point-count estimate is assumed.
-/

namespace BinaryHecke.Kloosterman

open Finset Polynomial

variable {F K : Type*} [Field F] [Field K] [CharP F 2] [CharP K 2]
  [DecidableEq F] [DecidableEq K] [Fintype F] [Fintype K] {m s q : ℕ}

/-- Affine equation on the ordinary model. -/
def eqn (A C x y : F) : Prop := y^2 + x*y = x^3 + A*x^2 + C^2

instance (A C x y : F) : Decidable (eqn A C x y) := by unfold eqn; infer_instance

/-- The projective point count is the number of affine solutions plus
one point at infinity. -/
def count (A C : F) : ℕ :=
  ((univ : Finset (F × F)).filter (fun p => eqn A C p.1 p.2)).card + 1

omit [Fintype F] [DecidableEq F] in
private theorem shift_ordinate (A C x t : F) (hx : x ≠ 0) :
    eqn A C x (x*t+C) ↔ t^2+t = A+(x+C/x) := by
  have h : (x*t+C)^2 + x*(x*t+C) = x^2*(t^2+t) + x*C + C^2 := by
    rw [add_sq, CharTwo.two_eq_zero (R := F),zero_mul,zero_mul,add_zero]
    ring
  unfold eqn
  rw [h,add_left_inj,← sub_eq_iff_eq_add',CharTwo.sub_eq_add]
  field_simp
  grind

private theorem fibre_count (hf : Fintype.card F = 2^m) (A C x : F) :
    ∑ y : F, (if eqn A C x y then (1:ℤ) else 0) = 1 + sign m A * summand m C x := by
  by_cases hx : x = 0
  · have he (y : F) : eqn A C 0 y ↔ y=C := by
      simp only [eqn, zero_mul, zero_pow (by decide : (3:ℕ) ≠ 0),
        zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero, zero_add]
      exact CharTwo.sq_injective.eq_iff
    simp [hx,he,summand]
  rw [summand,if_neg hx,← sign_add hf,← AS_fibre hf]
  let e := (Equiv.mulLeft₀ x hx).trans (Equiv.addRight C)
  symm
  refine Fintype.sum_equiv e _ _ fun t => ?_
  change _ = if eqn A C x (x*t+C) then 1 else 0
  simp only [shift_ordinate _ _ _ _ hx]

/-- Either sign of the binary Kloosterman sum can occur, depending on
the absolute trace of A. -/
theorem count_formula (hf : Fintype.card F = 2^m) (A C : F) :
    (count A C : ℤ) = Fintype.card F + 1 + sign m A * kl m C := by
  rw [count,Nat.cast_add,Nat.cast_one,← sum_boole,Fintype.sum_prod_type]
  simp_rw [fibre_count hf A C]
  rw [sum_add_distrib, ← mul_sum, kl]
  simp [add_comm,add_assoc,add_left_comm]

omit [CharP F 2] [CharP K 2] [Fintype K] [DecidableEq F] in
theorem preimage (e : F →+* K) (hf : Fintype.card F = s)
    {z : K} (hz : z^s = z) : ∃ c : F, e c=z := by
  have hs : 1 < s := hf ▸ Fintype.one_lt_card
  have hp := FiniteField.X_pow_card_sub_X_ne_zero K hs
  have h : ((X : K[X])^s-X).roots = (univ.image e).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hp
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      rw [eval_sub, eval_pow, eval_X, ← map_pow, ← hf, FiniteField.pow_card, sub_self]
    · rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hs,
        card_image_of_injective _ e.injective, card_univ,hf]
  have hmem : z ∈ (univ.image e).val := by
    rw [← h, mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X,hz,sub_self]
  obtain ⟨c,_,he⟩ := mem_image.mp hmem
  exact ⟨c,he⟩

/-- A coefficient in the quadratic subfield forces a restricted trace. -/
theorem descent_trace (e : F →+* K)
    (hf : Fintype.card F = 2^m) (hk : Fintype.card K = (2^m)^2)
    (A C : K) (hC : C ≠ 0) (hc : C^(2^m) = C) :
    ∃ u : ℤ,
      (Fintype.card K : ℤ) + 1 - count A C = u^2 - 2*Fintype.card F ∨
      (Fintype.card K : ℤ) + 1 - count A C = -(u^2 - 2*Fintype.card F) := by
  obtain ⟨c,rfl⟩ := preimage e hf hc
  have ht := quadratic e hf hk ((map_ne_zero e).mp hC)
  have hk' : Fintype.card K = 2^(2*m) := by rw [Nat.mul_comm 2 m,pow_mul,hk]
  rw [count_formula hk']
  refine ⟨kl m c, ?_⟩
  rcases sign_cases (m := 2*m) A with h|h
  · left
    rw [h]
    linarith
  · right
    rw [h]
    linarith


theorem descent_trace_auto (hk : Fintype.card K = (2^m)^2)
    (A C : K) (hC : C ≠ 0) (hc : C^(2^m) = C) :
    ∃ u : ℤ,
      (Fintype.card K : ℤ) + 1 - count A C = u^2 - 2*((2:ℤ)^m) ∨
      (Fintype.card K : ℤ) + 1 - count A C = -(u^2 - 2*((2:ℤ)^m)) := by
  classical
  have hm : 0 < m := by
    by_contra! h
    have hgt := Fintype.one_lt_card (α := K)
    rw [hk,Nat.eq_zero_of_le_zero h,pow_zero,one_pow] at hgt
    omega
  let F := GaloisField 2 m
  let _ : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = 2^m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm.ne'
  obtain ⟨e⟩ := BinaryKummer.Family.binary_embedding (dvd_mul_right m 2) hf
    (hk.trans (pow_mul (2:ℕ) m 2).symm)
  simpa only [hf, Nat.cast_pow, Nat.cast_ofNat] using descent_trace e hf hk A C hC hc

/-- In the chosen interval the only possible subfield traces are exactly
those tested by `Parameters.Avoid`. -/
theorem not_in_subfield {H : ℕ}
    (hs : s=2^m) (hq : q=s^8) (hk : Fintype.card K = q)
    (hi : q+1 ≤ H ∧ H ≤ q+1+2*s^4) (ha : Parameters.Avoid s q H)
    {A C : K} (hC : C ≠ 0) (hH : count A C = H) :
    C^(s^4) ≠ C := by
  intro hfix
  have hs4 : s^4 = 2^(m*4) := by rw [hs,pow_mul]
  have hk' : Fintype.card K = (2^(m*4))^2 := by rw [hk,hq, ← hs4,← pow_mul]
  rw [hs4] at hfix
  obtain ⟨u,hu⟩ := descent_trace_auto hk' A C hC hfix
  have hpow : (2:ℤ)^(m*4) = (s:ℤ)^4 := by exact_mod_cast hs4.symm
  rw [hpow,hk,hH] at hu
  have lo : (q:ℤ)+1 ≤ (H:ℤ) := by exact_mod_cast hi.1
  have hi' : (H:ℤ) ≤ (q:ℤ)+1+2*(s:ℤ)^4 := by exact_mod_cast hi.2
  have hsq : u^2 ≤ 4*(s:ℤ)^4 := by
    rcases hu with hu|hu <;> nlinarith [sq_nonneg ((s:ℤ)^2)]
  have hb : |u| ≤ 2*(s:ℤ)^2 := by
    by_contra! h
    have hl : (2*(s:ℤ)^2)^2 < |u|^2 :=
      pow_lt_pow_left₀ h (by positivity) (by decide)
    rw [sq_abs] at hl
    nlinarith
  exact hu.elim (ha u hb).1 (ha u hb).2

end BinaryHecke.Kloosterman

namespace BinaryHecke.Parameters.Good

open Kloosterman

variable {n a s q N C : ℕ}

/-- In addition to the size and trace constraints this cardinality
forces the model parameter out of the quadratic subfield, for every
curve realizing the selected order. -/
theorem choose_curve_nondescent (p : Parameters.Good n a s q N C)
    (K : Type*) [Field K] [CharP K 2] [DecidableEq K] [Fintype K]
    (hk : Fintype.card K = q) :
    ∃ H : ℕ, N^2 ∣ H ∧ 0 < H ∧ H ≤ 4*q ∧
      (q+1 ≤ H ∧ H ≤ q+1+2*s^4) ∧ Odd ((q:ℤ)+1-(H:ℤ)) ∧
      ∀ A c : K, c ≠ 0 → count A c = H → c^(s^4) ≠ c := by
  obtain ⟨H,hd,hp,hl,hi,ha,ho⟩ := p.choose_curve_card
  exact ⟨H,hd,hp,hl,hi,ho,fun _ _ hc hh =>
    not_in_subfield p.s_eq p.q_eq hk hi ha hc hh⟩

end BinaryHecke.Parameters.Good
