import BinaryCircle.PlaneDet

/-!
# Projective roots and counts of rational map directions

For the plane cut out by two evaluations we count maps through each
direction, including infinity. A fiber with more than one parameter has
both annihilator values zero, giving the full multiplicity `q+1`.
Equality of the two global totals then identifies every local count.
-/

namespace BinaryCircle.Plane

open Finset

variable {q : ℕ} {K F : Type*} [Field K] [CharP K 2] [DecidableEq K] [Field F]

namespace Form

variable [Fintype K] (B : Form q K)

/-- Projective classification in the singular case, including the
constant affine polynomial whose whole divisor is at infinity. -/
theorem singular (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (hd : B.disc = 0) :
    ∀ x, B.mult x =
      if x = (if B.e = 0 then none else some B.centre) then q+1 else 0 := by
  intro x
  by_cases he : B.e = 0
  · have ht : B.t = 0 := by_contra fun h => B.trace_disc he h hd
    have hf := B.nz.resolve_left (not_not.mpr he) |>.resolve_left (not_not.mpr ht)
    cases x <;> simp [mult,eval,he,ht,hd,hf,zero_pow (show q ≠ 0 by omega)]
  · cases x with
    | none => simp [mult,eval,he]
    | some z =>
      simp only [mult,if_neg he,B.degenerate_root hp (pow_twice hK B.t) hd he,
        if_pos hd,Option.some.injEq]

/-- In the nonsingular case the trace equation has one root at infinity.
The norm equation has all its roots in the affine chart. -/
theorem finite_card (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (hd : B.disc ≠ 0) :
    #{x : K | B.eval (some x) = 0} = if B.e = 0 then q else q+1 := by
  have ht := B.total hq hp hK
  rw [Fintype.sum_option] at ht
  simp only [B.simple hd,sum_boole,Nat.cast_id] at ht
  by_cases he : B.e = 0
  · rw [if_pos he]
    rw [eval,if_pos he] at ht
    omega
  · rw [if_neg he]
    rw [eval,if_neg he,zero_add] at ht
    exact ht

end Form

variable {u v : K × K} {ι : F →+* K}

omit [DecidableEq K] in
theorem free_of_det (ι : F →+* K) (hd : wedge u v ≠ 0) :
    ∀ a, combine ι u v a ≠ 0 := by
  rintro (_ | a) he
  · change u = 0 at he
    exact hd (by simp [wedge,he])
  · have h₁ : ι a*u.1+v.1 = 0 := congrArg Prod.fst he
    have h₂ : ι a*u.2+v.2 = 0 := congrArg Prod.snd he
    rw [CharTwo.add_eq_zero] at h₁ h₂
    apply hd
    rw [wedge,← h₁,← h₂,CharTwo.add_eq_zero]
    ring

private theorem two_parameters (hn : ∀ a, combine ι u v a ≠ 0)
    {a b : Option F} {x : Option K} (hab : a ≠ b)
    (ha : direction (combine ι u v a) = x) (hb : direction (combine ι u v b) = x) :
    line x u = 0 ∧ line x v = 0 := by
  have h₁ := (direction_iff (hn _) _).mp ha
  have h₂ := (direction_iff (hn _) _).mp hb
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some b =>
      change line x u = 0 at h₁
      rw [line_combine,h₁,mul_zero,zero_add] at h₂
      exact ⟨h₁,h₂⟩
  | some a =>
    rw [line_combine] at h₁
    cases b with
    | none =>
      change line x u = 0 at h₂
      rw [h₂,mul_zero,zero_add] at h₁
      exact ⟨h₂,h₁⟩
    | some b =>
      rw [line_combine,CharTwo.add_eq_zero] at h₂
      rw [CharTwo.add_eq_zero] at h₁
      by_cases hu : line x u = 0
      · exact ⟨hu,by rw [← h₁,hu,mul_zero]⟩
      exact (hab (congrArg some (ι.injective (mul_right_cancel₀ hu (h₁.trans h₂.symm))))).elim

theorem directions_injective (ι : F →+* K) (hd : wedge u v ≠ 0) :
    Function.Injective (fun a => direction (combine ι u v a)) := by
  intro a b h
  by_contra hab
  obtain ⟨h₁,h₂⟩ := two_parameters (free_of_det ι hd) hab h rfl
  exact hd (common_det_zero _ h₁ h₂)

variable [Fintype F]

/-- The rational map parameters taking the given direction. -/
def parameters (ι : F →+* K) (u v : K × K) (x : Option K) : Finset (Option F) :=
  univ.filter fun a => direction (combine ι u v a) = x

theorem parameters_le (hp : ∃ n : ℕ, q = 2^n) (hF : Fintype.card F = q)
    (hn : ∀ a, combine ι u v a ≠ 0) (x : Option K) :
    (parameters ι u v x).card ≤ (plane q u v).mult q x := by
  by_cases he : (parameters ι u v x).Nonempty
  · obtain ⟨a,ha⟩ := he
    have hz := graph_zero hp hF ι hn (mem_filter.mp ha).2
    rw [Raw.mult,if_pos hz]
    split
    · exact (Finset.card_le_univ _).trans (by rw [Fintype.card_option,hF])
    next hd =>
      apply Finset.card_le_one.mpr
      intro c hc b hb
      by_contra hcb
      obtain ⟨h₁,h₂⟩ := two_parameters hn hcb (mem_filter.mp hc).2 (mem_filter.mp hb).2
      apply hd
      rw [plane_disc hp,common_det_zero _ h₁ h₂,zero_pow (Nat.succ_ne_zero _)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

omit [CharP K 2] in
theorem parameters_sum (hF : Fintype.card F = q) (ι : F →+* K) [Fintype K]
    (u v : K × K) : (∑ x, (parameters ι u v x).card) = q+1 := by
  unfold parameters
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [hF]

variable [Fintype K]

/-- The multiplicity is exactly the number of rational projective
parameters, for rank two and for the collapsed rank-one case. -/
theorem counts (hp : ∃ n : ℕ, q = 2^n) (hF : Fintype.card F = q)
    (hK : Fintype.card K = q^2) (hn : ∀ a, combine ι u v a ≠ 0) (x : Option K) :
    (plane q u v).mult q x = (parameters ι u v x).card := by
  have hq := Fintype.one_lt_card (α := F)
  rw [hF] at hq
  have htot := (plane q u v).total hp hK (plane_nonzero hF ι hn)
    (plane_compatible hp hK u v) hq
  have hsum := (parameters_sum hF ι u v).trans htot.symm
  exact ((Finset.sum_eq_sum_iff_of_le (fun y _ => parameters_le hp hF hn y)).mp
    hsum x (mem_univ x)).symm

/-- Weighted version for substitution into a circle row. -/
theorem sum_directions (hp : ∃ n : ℕ, q = 2^n) (hF : Fintype.card F = q)
    (hK : Fintype.card K = q^2) (hn : ∀ a, combine ι u v a ≠ 0)
    {R : Type*} [CommRing R] (w : Option K → R) :
    ∑ x, ((plane q u v).mult q x : R) * w x = ∑ a, w (direction (combine ι u v a)) := by
  let f := fun a => direction (combine ι u v a)
  refine Eq.trans ?_ (Finset.sum_fiberwise univ f (fun a => w (f a)))
  apply Finset.sum_congr rfl
  intro x _
  rw [counts hp hF hK hn]
  change ((parameters ι u v x).card : R) * w x = ∑ a ∈ parameters ι u v x, w (f a)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun a ha => congrArg w (mem_filter.mp ha).2.symm

end BinaryCircle.Plane
