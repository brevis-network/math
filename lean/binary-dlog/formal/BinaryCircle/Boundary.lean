import BinaryCircle.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Boundary correction for a circle of modification directions

On the rational subline directions the stable value has to be divided
by q+1. Counting the split targets supplies the corresponding correction.
The formulas use natural multiplicities, so a circle supported at a
single point contributes with its full multiplicity.
-/

noncomputable section

namespace BinaryCircle.Boundary

open Finset

variable {T X R : Type*} [CommRing R] {q : ℕ}

/-- A pointwise description of the nondegenerate source case. The
count e' on an absent subline is unrestricted. -/
def Counts (z : T → X) (n : X → ℕ) (e e' : T → ℕ) : Prop :=
  ∀ t, (e t = 0 ∧ n (z t) = e' t) ∨
    (e t = 1 ∧ n (z t) = 1 ∧ (e' t = 0 ∨ e' t = 1))

/-- Stable values have a factor q+1 in the circle columns on the
boundary and factor one elsewhere. -/
def Scaled (q : ℕ) (z : T → X) (p B : X → R) : Prop :=
  (∀ t, p (z t) = ((q:R)+1)*B (z t)) ∧ ∀ x, x ∉ Set.range z → p x = B x

def normalize (z : T → X) (p : X → R) (hu : IsUnit ((q:R)+1)) (x : X) : R := by
  classical
  exact if x ∈ Set.range z then (hu.unit⁻¹).val*p x else p x

theorem normalize_scaled (z : T → X) (p : X → R) (hu : IsUnit ((q:R)+1)) :
    Scaled q z p (normalize z p hu) := by
  constructor
  · intro t
    have h := Units.mul_inv hu.unit
    rw [hu.unit_spec] at h
    rw [normalize,if_pos (Set.mem_range_self t),← mul_assoc,h,one_mul]
  · intro x hx
    rw [normalize,if_neg hx]

variable {z : T → X} {p B : X → R} {n : X → ℕ} {e e' : T → ℕ}

/-- Remove the normalizing factor using only cancellation by a unit
in the coefficient ring. -/
theorem Scaled.at_boundary (hs : Scaled q z p B) (hu : IsUnit ((q:R)+1))
    (t : T) {w : R} (hp : (q:R)*p (z t) = ((q:R)+1)*w) :
    (q:R)*B (z t) = w := by
  apply hu.mul_left_cancel
  rw [mul_left_comm,← hs.1, hp]

variable [Fintype T] [Fintype X]

/-- Count actual rational sublines, rather than geometric factors. -/
def total (z : T → X) (B : X → R) (e : T → ℕ) : R :=
  ∑ t, (e t:R) * B (z t)

/-- The rank-one projective maps have already been included in the
circle. Removing them gives the stable targets. -/
def stable (z : T → X) (B : X → R) (n : X → ℕ) (e : T → ℕ) : R :=
  (∑ x, (n x:R)*B x) - total z B e

/-- Every unstable target is in a finite orbit. Its value is the
rational splitting value if and only if e'=1 at the quotient label. -/
def unstable (q : ℕ) (z : T → X) (B : X → R) (e e' : T → ℕ) : R :=
  ∑ t, (e t:R) * (if e' t = 1 then (1-(q:R))*B (z t) else B (z t))

theorem weighted (hz : Function.Injective z) (hs : Scaled q z p B) (n : X → ℕ) :
    (∑ x, (n x:R)*p x) = (∑ x, (n x:R)*B x) + (q:R)*total z B (n ∘ z) := by
  classical
  have him : univ.filter (fun x => x ∈ Set.range z) = univ.image z := by
    ext x
    simp
  calc
    _ = ∑ x, ((n x:R)*B x + (q:R)*(if x ∈ Set.range z then (n x:R)*B x else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ Set.range z
      · rw [if_pos h]
        obtain ⟨t,rfl⟩ := h
        rw [hs.1]
        ring
      · rw [if_neg h,hs.2 _ h,mul_zero,add_zero]
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum,← sum_filter,him,sum_image hz.injOn]
      rfl

omit [Fintype T] [Fintype X] in
private theorem count_correction (q : ℕ) (hc : Counts z n e e') (B : X → R) (t : T) :
    (e t:R) * (if e' t = 1 then (1-(q:R))*B (z t) else B (z t)) =
      (e t:R)*B (z t) + (q:R)*((n (z t):R)*B (z t)) -
        (q:R)*((e t:R)*B (z t)) - (q:R)*((e' t:R)*B (z t)) := by
  rcases hc t with ⟨he,hn⟩|⟨he,hn,h'⟩
  · simp [he,hn]
  · rcases h' with h'|h' <;> simp [he,hn,h']
    ring

omit [Fintype X] in
theorem unstable_correction (q : ℕ) (hc : Counts z n e e') (B : X → R) :
    unstable q z B e e' = total z B e + (q:R)*total z B (n ∘ z) -
      (q:R)*total z B e - (q:R)*total z B e' := by
  rw [unstable,Finset.sum_congr rfl (fun t _ => count_correction q hc B t)]
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,total,Function.comp_apply]

/-- Substitute the circle row, retaining both boundary corrections.
No inversion is performed in this calculation. -/
theorem upper_of_counts (hz : Function.Injective z) (hs : Scaled q z p B)
    (hc : Counts z n e e') {g g' a φ φ' : R}
    (hcircle : (∑ x, (n x:R)*p x) = g+g')
    (hG : g = (q:R)*total z B e - a*φ)
    (hG' : g' = (q:R)*total z B e' - a*φ') :
    stable z B n e + unstable q z B e e' = -a*(φ+φ') := by
  rw [stable,unstable_correction q hc]
  calc
    _ = (∑ x, (n x:R)*p x) - (q:R)*total z B e - (q:R)*total z B e' := by
      rw [weighted hz hs]
      ring
    _ = _ := by rw [hcircle,hG,hG']; ring

end BinaryCircle.Boundary

namespace BinaryCircle.Data

open Boundary

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {q : ℕ} {u : Rˣ} {d : T → R} {p : Bool → X → R}

/-- Values on the stable target at the selected determinant. -/
def B (D : Data T Γ X I R) (p : Bool → X → R) (hu : IsUnit ((q:R)+1)) (j : Bool) :
    X → R := normalize (D.z j) (p j) hu

theorem B_scaled (D : Data T Γ X I R) (p : Bool → X → R)
    (hu : IsUnit ((q:R)+1)) (j : Bool) : Scaled q (D.z j) (p j) (D.B p hu j) :=
  normalize_scaled _ _ _

private theorem rational_fixed (D : Data T Γ X I R) (t : T) : D.σ (D.ι t) = D.ι t :=
  (D.fixed _).mpr ⟨t,rfl⟩

private theorem rational_trace (D : Data T Γ X I R) (t : T) : D.tr (D.ι t) = 2 • t := by
  apply D.inj
  rw [D.tr_spec,rational_fixed,two_nsmul,map_add]

private theorem sigma_trace (D : Data T Γ X I R) (t : Γ) : D.tr (D.σ t) = D.tr t := by
  apply D.inj
  rw [D.tr_spec,D.tr_spec,D.invol t,add_comm]

namespace Valid

variable (H : D.Valid q u)

include H in
theorem z_inj (j : Bool) : Function.Injective (D.z j) := by
  intro t w he
  rcases (H.labels j _ _).mp he with hv|hv
  · exact D.inj hv.symm
  · have hσ := congrArg D.σ hv
    rw [partner,map_sub,map_add,rational_fixed,rational_fixed,rational_fixed,H.anti] at hσ
    rw [partner] at hv
    exact (H.distinct (add_left_cancel (sub_left_inj.mp (hv.symm.trans hσ)))).elim

include H in
theorem chi_conjugate (t : Γ) : D.χ (D.σ t) = (D.χ t)⁻¹ := by
  have h := H.trivial (D.tr t)
  rw [D.tr_spec,H.add] at h
  exact eq_inv_of_mul_eq_one_right h

include H in
theorem theta_rational (d : T → R) (j : Bool) (t : T) :
    D.theta d j (D.ι t) = d (D.b j-2 • t) := by
  rw [theta,H.trivial,Units.val_one,one_mul,rational_trace]

include H in
private theorem partner_character (j : Bool) (t : T) :
    D.χ (D.partner j (D.ι t)) = (u⁻¹)^2 := by
  have h := H.add (D.partner j (D.ι t)) (D.ι t)
  rw [partner,sub_add_cancel,H.trivial,mul_one,H.add,H.trivial,one_mul,H.marked] at h
  exact h.symm

include H in
private theorem partner_trace (j : Bool) (t : T) :
    D.b j - D.tr (D.partner j (D.ι t)) = -(D.b j - 2 • t) := by
  apply D.inj
  rw [map_sub,D.tr_spec,partner,map_sub,map_add,rational_fixed,rational_fixed,
    H.anti,map_neg,map_sub,two_nsmul,map_add]
  abel

end Valid

namespace Solves

variable [Fintype X] (S : D.Solves d p) (H : D.Valid q u)
include S H

/-- The companion of a rational point contributes the inverse q
weight. In particular double geometric fibers cause no ambiguity at
a rational boundary label. -/
theorem boundary_value (j : Bool) (t : T) :
    p j (D.z j t) = (1+(u⁻¹).val^2)*d (D.b j-2 • t) := by
  rw [z,S.fiber,H.theta_rational,theta,H.partner_character,H.partner_trace,
    S.even,Units.val_pow_eq_pow_val,add_mul,one_mul]

theorem qB (hu : IsUnit ((q:R)+1)) (j : Bool) (t : T) :
    (q:R) * D.B p hu j (D.z j t) = d (D.b j-2 • t) := by
  apply (D.B_scaled p hu j).at_boundary hu
  rw [S.boundary_value H,← mul_assoc,mul_add,mul_one,
    show (q:R)*(u⁻¹).val^2 = 1 by rw [← H.square,← mul_pow,Units.mul_inv,one_pow]]

end Solves

end BinaryCircle.Data

namespace BinaryCircle.Boundary

/-- The four semistable possibilities. The split Boolean distinguishes
a direct sum of two equal lines from the nonsplit self-extension. -/
inductive Semistable (T Γ : Type*) where
  | pair (t w : T)
  | self (t : T) (split : Bool)
  | conj (t : Γ)

namespace Semistable

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    (W : Semistable T Γ)

/-- The two geometric line labels, with multiplicities. -/
def labels (D : Data T Γ X I R) : Γ × Γ :=
  match W with
  | .pair t w => (D.ι t,D.ι w)
  | .self t _ => (D.ι t,D.ι t)
  | .conj t => (t,D.σ t)

/-- No ordering of a divisor is required. -/
def «matches» (D : Data T Γ X I R) (v : Γ × Γ) : Prop :=
  v = W.labels D ∨ v = (W.labels D).swap

/-- The number of actual rational sublines of each class. -/
def count (q : ℕ) (x : T) : ℕ := by
  classical
  exact match W with
    | .pair t w => (if x=t then 1 else 0) + (if x=w then 1 else 0)
    | .self t split => if x=t then (if split then q+1 else 1) else 0
    | .conj _ => 0

/-- The elementary spherical value of this type. -/
def phi (D : Data T Γ X I R) (q : ℕ) : R :=
  match W with
  | .pair _ _ => 0
  | .self _ split => if split then (q:R)-1 else -1
  | .conj t => -(D.χ t).val - ((D.χ t)⁻¹).val

variable [Fintype T] (z : T → X) (B : X → R) (q : ℕ)

omit [AddCommGroup T] [AddCommGroup Γ] in
theorem pair_total (t w : T) :
    total z B ((pair t w : Semistable T Γ).count q) = B (z t) + B (z w) := by
  classical
  simp [total,count,add_mul,Finset.sum_add_distrib,ite_mul]

omit [AddCommGroup T] [AddCommGroup Γ] in
theorem self_total (t : T) (split : Bool) :
    total z B ((self t split : Semistable T Γ).count q) =
      (if split then ((q:R)+1) else 1)*B (z t) := by
  classical
  cases split <;> simp [total,count,ite_mul]

omit [AddCommGroup T] [AddCommGroup Γ] in
theorem conj_total (t : Γ) :
    total z B ((conj t : Semistable T Γ).count q) = 0 := by simp [total,count]

end Semistable
end BinaryCircle.Boundary

namespace BinaryCircle.Data.Solves

open Boundary

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {q : ℕ} {u : Rˣ} {d : T → R} {p : Bool → X → R}
    [Fintype T] [Fintype X] (S : D.Solves d p) (H : D.Valid q u)
    (hu : IsUnit ((q:R)+1))

include S H hu in
/-- For determinant δ the contribution of the two geometric line
factors equals q times the sum over actual rational sublines, corrected
by the spherical value. This works for either sign of the shift. -/
theorem identity_BG (j : Bool) (δ : T) (i : I) (W : Semistable T Γ)
    (hw : W.matches D (D.pair δ i)) :
    D.total d j δ i =
      (q:R)*Boundary.total (D.z j) (D.B p hu j) (W.count q) - d (D.b j-δ)*W.phi D q := by
  have hs : (W.labels D).1+(W.labels D).2 = D.ι δ := by
    have he := H.sum δ i
    rcases hw with h|h
    · rwa [h] at he
    · rw [h] at he
      exact (add_comm _ _).trans he
  have hg : D.total d j δ i = D.theta d j (W.labels D).1 + D.theta d j (W.labels D).2 := by
    rcases hw with h|h
    · rw [Data.total,h]
    · rw [Data.total,h,add_comm]
      rfl
  rw [hg]
  cases W with
  | pair t w =>
    rw [Semistable.pair_total]
    simp only [Semistable.labels,Semistable.phi,H.theta_rational,mul_zero,sub_zero,
      mul_add,S.qB H hu]
  | self t split =>
    have hd : 2 • t=δ := D.inj (by rw [two_nsmul,map_add]; exact hs)
    rw [Semistable.self_total]
    simp only [Semistable.labels,H.theta_rational,Semistable.phi,← hd]
    rw [mul_left_comm (q:R),S.qB H hu]
    cases split <;> simp
    ring
  | conj t =>
    have ht : D.tr t = δ := D.inj ((D.tr_spec t).trans hs)
    rw [Semistable.conj_total]
    simp only [Semistable.labels,Semistable.phi,theta,sigma_trace,H.chi_conjugate,ht]
    ring

include S H hu in
/-- The upper modification formula in the generic semistable case.
The two divisors and the circle may all have repeated points. -/
theorem upper (j : Bool) (a : T) (i k : I) (W W' : Semistable T Γ)
    (h₁ : W.matches D (D.pair (D.b j-a) i))
    (h₂ : W'.matches D (D.pair (D.b j+a) k))
    (hc : Counts (D.z j) (D.mult j a i k) (W.count q) (W'.count q)) :
    stable (D.z j) (D.B p hu j) (D.mult j a i k) (W.count q) +
      unstable q (D.z j) (D.B p hu j) (W.count q) (W'.count q) =
        -d a * (W.phi D q + W'.phi D q) := by
  refine upper_of_counts (H.z_inj j) (D.B_scaled p hu j) hc (S.circle j a i k) ?_ ?_
  · rw [S.identity_BG H hu j _ i W h₁,sub_sub_cancel]
  · rw [S.identity_BG H hu j _ k W' h₂,show D.b j-(D.b j+a) = -a by abel,S.even]

end BinaryCircle.Data.Solves
