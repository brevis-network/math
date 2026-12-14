import BinaryCircle.Boundary
import Mathlib.Data.Fintype.Sum

/-!
# Exact theta sums of translated degree-two divisors

For a pencil without rational double points, the labels in one divisor
come from either two rational tags or two tags in the trace fibre.
The common character term and the boundary corrections can therefore
be recovered by summing over a single disjoint union of labels.
-/

namespace BinarySecant.Rows

open BinaryCircle

variable {T Γ X J R L N : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X J R} {q : ℕ} {u : Rˣ} {d : T → R} {p : Bool → X → R}

private theorem tr_rational (t : T) : D.tr (D.ι t) = t+t := by
  apply D.inj
  rw [D.tr_spec,map_add,(D.fixed _).mpr ⟨t,rfl⟩]

/-- Translation along a rational point leaves the character unchanged.
The trace-fibre label contributes at the doubled parameter. -/
theorem theta_trace (H : D.Valid q u) (d : T → R) (j : Bool) (r : T)
    (z : Γ) (hz : D.tr z = D.b j) :
    D.theta d j (z - D.ι r) = (D.χ z).val * d (r+r) := by
  have hc := H.add (z - D.ι r) (D.ι r)
  rw [sub_add_cancel,H.trivial,mul_one] at hc
  rw [Data.theta,← hc,map_sub,hz,tr_rational,sub_sub_cancel]

omit [AddCommGroup Γ] in
/-- A divisor contributes the sum over the two tags with its label.
The order chosen by the finite enumeration is immaterial. -/
theorem sum_pair {A : Type*} [Fintype A] [DecidableEq L]
    (tag : A → Γ) (v : A → L) (i : L) (x y : Γ) (f : Γ → R)
    (inj : Function.Injective tag)
    (hx : ∃ t, tag t = x) (hy : ∃ t, tag t = y) (hne : x ≠ y)
    (hp : ∀ t, v t = i ↔ tag t = x ∨ tag t = y) :
    (∑ t, if v t = i then f (tag t) else 0) = f x + f y := by
  classical
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hab : a ≠ b := fun e => hne (congrArg tag e)
  have h (t) :
      (if v t = i then f (tag t) else 0) =
        (if t = a then f (tag a) else 0) + (if t = b then f (tag b) else 0) := by
    by_cases ha : t = a
    · subst t
      simp [hp,hab]
    by_cases hb : t = b
    · subst t
      simp [hp,ha]
    simp [hp,inj.eq_iff,ha,hb]
  simp only [h, Finset.sum_add_distrib]
  simp

/-- Tags for the two parts of the pencil, with the rational tags
reindexed so that their translated labels are the original points. -/
def tag (D : Data T Γ X J R) (z : N → Γ) (r : T) : T ⊕ N → Γ :=
  Sum.elim (fun t => D.ι (t+r)) z

theorem tag_injective {j : Bool} (z : N → Γ)
    (hinj : Function.Injective z) (htr : ∀ t, D.tr (z t) = D.b j)
    (hodd : ∀ t, t+t ≠ D.b j) (r : T) :
    Function.Injective (tag D z r) := by
  have hsep (t : T) (a : N) : D.ι t ≠ z a := by
    intro h
    apply hodd t
    rw [← tr_rational (D:=D),h,htr]
  rintro (t|t) (w|w)
  · change D.ι (t+r) = D.ι (w+r) → _
    intro h
    exact congrArg Sum.inl (add_right_cancel (D.inj h))
  · exact fun h => (hsep (t+r) w h).elim
  · exact fun h => (hsep (w+r) t h.symm).elim
  · exact fun h => congrArg Sum.inr (hinj h)


/-- Boundary normalization using just one chart. This is the fiber
equation at a rational point, multiplied by q for use in row subtraction. -/
theorem boundary (H : D.Valid q u) (j : Bool) (p : X → R)
    (even : ∀ a, d (-a) = d a)
    (fiber : ∀ t, p (D.label j t) = D.theta d j t + D.theta d j (D.partner j t))
    (t : T) : (q:R) * p (D.z j t) = ((q:R)+1)*d (D.b j - 2 • t) := by
  have hc := H.add (D.partner j (D.ι t)) (D.ι t)
  rw [Data.partner, sub_add_cancel, H.trivial, mul_one, H.add, H.trivial, one_mul, H.marked] at hc
  have hA : D.tr D.A = 0 := by
    apply D.inj
    rw [D.tr_spec, H.anti, add_neg_cancel, map_zero]
  have hw : D.b j - D.tr (D.partner j (D.ι t)) = -(D.b j - 2 • t) := by
    rw [Data.partner, map_sub, map_add, tr_rational, tr_rational, hA, two_nsmul]
    abel
  have hu : (q:R)*(u⁻¹).val^2 = 1 := by rw [← H.square,← mul_pow,Units.mul_inv,one_pow]
  rw [Data.z,fiber,H.theta_rational,Data.theta,hw,even,Data.partner,← hc,
      Units.val_pow_eq_pow_val,mul_add,← mul_assoc,hu,one_mul,add_mul,one_mul]

section Shift

variable {S : Type*} [CommRing S] [Fintype T] [Fintype N] [DecidableEq L]

/-- Reindex an actual translated pair by its tags in the original
pencil. The conditions specify exactly which rational and trace-fiber
labels occur. They are conditions on points, independent of any solution. -/
theorem total (H : D.Valid q u) (d : T → R) (j : Bool)
    (z : N → Γ) (v : T → L) (k : N → L)
    (hinj : Function.Injective z) (htr : ∀ t, D.tr (z t) = D.b j)
    (hodd : ∀ t, t+t ≠ D.b j)
    (r δ : T) (i : L) (c : J)
    (hne : (D.pair δ c).1 ≠ (D.pair δ c).2)
    (first : ∃ t, tag D z r t = (D.pair δ c).1 + D.ι r)
    (second : ∃ t, tag D z r t = (D.pair δ c).2 + D.ι r)
    (rat : ∀ t, v (t+r) = i ↔ D.ι t = (D.pair δ c).1 ∨ D.ι t = (D.pair δ c).2)
    (conj : ∀ t, k t = i ↔ z t = (D.pair δ c).1 + D.ι r ∨ z t = (D.pair δ c).2 + D.ι r)
    (red : S →+* R) (C : N → S) (hred : ∀ t, red (C t) = (D.χ (z t)).val) :
    D.total d j δ c =
      (∑ t : T, if i = v (t+r) then d (D.b j - 2 • t) else 0) +
      d (r+r) * red (∑ t with k t = i, C t) := by
  let a : T ⊕ N → L := Sum.elim (fun t => v (t+r)) k
  have ha (t) : a t = i ↔ tag D z r t = (D.pair δ c).1 + D.ι r ∨
      tag D z r t = (D.pair δ c).2 + D.ι r := by
    cases t with
    | inl t =>
      change v (t+r) = i ↔ D.ι (t+r) = _ ∨ D.ι (t+r) = _
      rw [map_add,add_left_inj,add_left_inj,rat]
    | inr t => exact conj t
  have hs := sum_pair (tag D z r) a i _ _ (fun w => D.theta d j (w-D.ι r))
    (tag_injective z hinj htr hodd r) first second
    (fun e => hne (add_right_cancel e)) ha
  rw [Fintype.sum_sum_type,add_sub_cancel_right,add_sub_cancel_right] at hs
  rw [Data.total, ← hs,Finset.sum_filter,map_sum,Finset.mul_sum]
  congr 1
  · refine Fintype.sum_congr _ _ fun t => ?_
    change (if v (t+r) = i then D.theta d j (D.ι (t+r) - D.ι r) else 0) = _
    simp only [map_add,add_sub_cancel_right,H.theta_rational,eq_comm (a:=i)]
  · refine Fintype.sum_congr _ _ fun t => ?_
    change (if k t = i then D.theta d j (z t - D.ι r) else 0) = _
    by_cases e : k t = i
    · rw [if_pos e,if_pos e,theta_trace H d j r _ (htr t),hred,mul_comm]
    · rw [if_neg e,if_neg e,map_zero,mul_zero]

end Shift

end BinarySecant.Rows
