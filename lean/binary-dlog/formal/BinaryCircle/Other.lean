import BinaryCircle.Basic
import BinaryCircle.Boundary
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Support
import Mathlib.Data.Set.Finite.Range

/-!
# Exceptional flags and averaging over determinant twists

The multiset of target orbits records one entry per modification direction.
Its entries and the classification of the two degree-zero bundles are the
geometric inputs. We compute the sum over directions in the coefficient
ring and then pass from two chosen determinants to a twist-invariant function.
-/

noncomputable section

namespace BinaryCircle

open Finset
open Multiset (replicate)

variable {T Γ X I R E O F : Type*} {q : ℕ}

/-- Orbits relevant to the odd-degree function. The high-line flag and
all bundles of larger instability have value zero. -/
inductive Target (T X : Type*) where
  | stable (x : X)
  | zero
  | rational (t : T)
  | outside (t : T)

namespace Target

variable [CommRing R]

/-- Values on the stable bundle and the three split flag orbits. -/
def value (q : ℕ) (z : T → X) (B : X → R) : Target T X → R
  | .stable x => B x
  | .zero => 0
  | .rational t => (1-(q:R))*B (z t)
  | .outside t => B (z t)

/-- Add the values of all targets, including repetitions. -/
def weigh (q : ℕ) (z : T → X) (B : X → R) : Multiset (Target T X) →+ R where
  toFun M := (M.map (value q z B)).sum
  map_zero' := by simp
  map_add' M N := by rw [Multiset.map_add,Multiset.sum_add]

theorem weigh_singleton (q : ℕ) (z : T → X) (B : X → R) (x : Target T X) :
    weigh q z B {x} = value q z B x := by
  change (Multiset.map _ {x}).sum = _
  rw [Multiset.map_singleton,Multiset.sum_singleton]

theorem weigh_replicate (q : ℕ) (z : T → X) (B : X → R) (k : ℕ) (x : Target T X) :
    weigh q z B (replicate k x) = (k:R)*value q z B x := by
  change (Multiset.map _ (replicate k x)).sum = _
  rw [Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul]

variable [Fintype T] [Fintype X]

/-- In the general case put the rank-one maps back into the stable
list. The augmented list consists of the circle and one split target
for each rational subline of the source. -/
def General (z : T → X) (n : X → ℕ) (e e' : T → ℕ) (M : Multiset (Target T X)) : Prop :=
  M + (∑ t, replicate (e t) (.stable (z t))) =
    (∑ x, replicate (n x) (.stable x)) +
    ∑ t, replicate (e t) (if e' t = 1 then .rational t else .outside t)

theorem General.sum {z : T → X} {n : X → ℕ} {e e' : T → ℕ} {M : Multiset (Target T X)}
    (h : General z n e e' M) (q : ℕ) (B : X → R) :
    weigh q z B M = Boundary.stable z B n e + Boundary.unstable q z B e e' := by
  have hv (t : T) :
      value q z B (if e' t = 1 then .rational t else .outside t) =
        if e' t = 1 then (1-(q:R))*B (z t) else B (z t) := by split <;> rfl
  unfold General at h
  have he := congrArg (weigh q z B) h
  simp only [map_add,map_sum,weigh_replicate,hv] at he
  simp only [value] at he
  rw [Boundary.stable,Boundary.total,Boundary.unstable,sub_add_eq_add_sub]
  exact eq_sub_of_add_eq he

end Target

variable [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X I R} {u : Rˣ} {d : T → R} {p : Bool → X → R}

/-- The two conjugate factors of the modified repeated bundle are
t+a±A. Their character values are inverse to one another. -/
def transversePhi (D : Data T Γ X I R) (a t : T) : R :=
  let c := D.χ (D.ι (t+a) + D.A)
  (-c.val) - (c⁻¹).val

/-- The exceptional multiset rows. The last index is the value of
Φ(W)+Φ(W'). For the unstable sources with all contributions zero, the
high line either has degree at least two or contains the flag. -/
inductive Exceptional (D : Data T Γ X I R) (q : ℕ) (j : Bool) (a : T) :
    Multiset (Target T X) → R → Prop
  | alignedPair (t : T) :
      Exceptional D q j a
        (replicate (q-1) (.stable (D.z j t)) + {.zero} + {.rational t}) 0
  | alignedExtension (t : T) (ht : D.b j - 2 • t = a) :
      Exceptional D q j a (replicate q (.stable (D.z j t)) + {.zero}) (-1)
  | alignedRepeated (t : T) (ht : D.b j - 2 • t = a) :
      Exceptional D q j a (replicate q (.rational t) + {.zero}) ((q:R)-1)
  | transverseRepeated (t : T) (ht : D.b j - 2 • t = a) :
      Exceptional D q j a (replicate (q+1) (.outside t)) ((q:R)-1+transversePhi D a t)
  | vanishing :
      Exceptional D q j a (replicate (q+1) .zero) 0
  | transversePair (t : T) :
      Exceptional D q j a (replicate (q-1) (.outside t) + {.zero} + {.rational t}) 0
  | transverseSplit (t : T) (ht : D.b j - 2 • t = -a) :
      Exceptional D q j a (replicate q (.rational t) + {.zero}) ((q:R)-1)
  | transverseExtension (t : T) (ht : D.b j - 2 • t = -a) :
      Exceptional D q j a (replicate q (.outside t) + {.zero}) (-1)

private theorem transverse_value (H : D.Valid q u) (a t : T) :
    transversePhi D a t = -(u⁻¹).val^2 - (q:R) := by
  unfold transversePhi
  rw [H.add,H.trivial,one_mul,H.marked]
  dsimp only
  rw [← inv_pow,inv_inv,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,H.square]

/-- Evaluate every exceptional row. For a transverse repeated bundle,
the inverse of q comes from the marked character, so no field
hypothesis on the coefficients is needed. -/
theorem Exceptional.upper {j : Bool} {a : T} {M : Multiset (Target T X)} {h : R}
    (hc : Exceptional D q j a M h) (H : D.Valid q u) (hq : 0 < q)
    (B : X → R) (hb : ∀ t, (q:R)*B (D.z j t) = d (D.b j - 2 • t))
    (hd : ∀ t, d (-t) = d t) :
    Target.weigh q (D.z j) B M = -d a * h := by
  have pos (t : T) (ht : D.b j - 2 • t = a) : (q:R)*B (D.z j t) = d a := by
    rw [hb,ht]
  have neg (t : T) (ht : D.b j - 2 • t = -a) : (q:R)*B (D.z j t) = d a := by
    rw [hb,ht,hd]
  cases hc <;> simp only [map_add,Target.weigh_replicate,Target.weigh_singleton,
    Target.value,Nat.cast_sub hq,Nat.cast_add,Nat.cast_one]
  · ring
  · rename_i t ht
    rw [← pos t ht]
    ring
  · rename_i t ht
    rw [← pos t ht]
    ring
  · rename_i t ht
    rw [← pos t ht,transverse_value H]
    have hu : (q:R) * (u⁻¹).val^2 = 1 := by
      rw [← H.square,← mul_pow,Units.mul_inv,one_pow]
    calc
      _ = ((q:R)+(q:R)*(u⁻¹).val^2)*B (D.z j t) := by rw [hu]
      _ = _ := by ring
  · ring
  · ring
  · rename_i t ht
    rw [← neg t ht]
    ring
  · rename_i t ht
    rw [← neg t ht]
    ring

/-- Normalized degree-zero and degree-one classes are E and O. Their
degree-zero twists are additive actions. The direction coordinates
are allowed to change when the source is twisted. -/
structure Modifications (q : ℕ) (T X E O : Type*) [AddCommGroup T]
    [AddAction T E] [AddAction T O] where
  detEven : E → T
  detOdd : O → T
  upper : T → E → Fin (q+1) → O
  shape : Bool → O → Target T X
  twist_det : ∀ (t : T) w, detEven (t +ᵥ w) = detEven w + 2 • t
  upper_det : ∀ a w i, detOdd (upper a w i) = detEven w + a
  transport : ∀ (t : T) a w, ∃ e : Equiv.Perm (Fin (q+1)),
    ∀ i, t +ᵥ upper a w i = upper a (t +ᵥ w) (e i)

namespace Modifications

variable [AddAction T E] [AddAction T O] (M : Modifications q T X E O)

/-- All upper modifications with their stable or split flag labels. -/
def targets (j : Bool) (a : T) (w : E) : Multiset (Target T X) :=
  (univ : Finset (Fin (q+1))).val.map (fun i => M.shape j (M.upper a w i))

/-- The chosen finite columns contain the full twist orbit of every
potentially nonzero target. -/
def Supported (ι : F ↪ O) : Prop :=
  ∀ j (t : T) y, y ∉ Set.range ι → M.shape j (t +ᵥ y) = .zero

variable [Fintype T] [Fintype X]

/-- Geometric inputs at the two representative determinants. The
classification uses only multisets, divisor labels, subline counts
and the spherical values of the source and its marked modification.
In particular it does not refer to a solution of the circle system. -/
structure Counts (D : Data T Γ X I R) (h : E → R) : Prop where
  representatives : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = D.b j
  invariant : ∀ (t : T) w, h (t +ᵥ w) = h w
  rows : ∀ j a w, M.detEven w + a = D.b j →
    Exceptional D q j a (M.targets j a w) (h w) ∨
    ∃ (i k : I) (W W' : Boundary.Semistable T Γ),
      W.matches D (D.pair (D.b j-a) i) ∧ W'.matches D (D.pair (D.b j+a) k) ∧
      Boundary.Counts (D.z j) (D.mult j a i k) (W.count q) (W'.count q) ∧
      Target.General (D.z j) (D.mult j a i k) (W.count q) (W'.count q) (M.targets j a w) ∧
      h w = W.phi D q + W'.phi D q

variable {h : E → R}

/-- The upper equation at a representative determinant, with the
general and exceptional cases using the same values on odd classes. -/
theorem upper_sum (C : M.Counts D h) (H : D.Valid q u) (S : D.Solves d p)
    (hq : 0 < q) (hu : IsUnit ((q:R)+1))
    (j : Bool) (a : T) (w : E) (hw : M.detEven w + a = D.b j) :
    (∑ i, Target.value q (D.z j) (D.B p hu j) (M.shape j (M.upper a w i))) =
      -d a * h w := by
  have he : (∑ i, Target.value q (D.z j) (D.B p hu j) (M.shape j (M.upper a w i))) =
      Target.weigh q (D.z j) (D.B p hu j) (M.targets j a w) := by
    rw [Finset.sum_eq_multiset_sum,targets]
    change _ = (Multiset.map (Target.value q (D.z j) (D.B p hu j))
      (Multiset.map (fun i => M.shape j (M.upper a w i)) univ.val)).sum
    rw [Multiset.map_map]
    rfl
  rw [he]
  rcases C.rows j a w hw with hc|⟨i,k,W,W',h₁,h₂,hc,hg,hh⟩
  · exact hc.upper H hq _ (S.qB H hu j) S.even
  · rw [hh,hg.sum]
    exact S.upper H hu j a i k W W' h₁ h₂ hc

omit [Fintype T] [Fintype X] in
private theorem transport_sum (v : O → R) (a : T) (w : E) (t : T) :
    (∑ i, v (t +ᵥ M.upper a w i)) = ∑ i, v (M.upper a (t +ᵥ w) i) := by
  obtain ⟨e,he⟩ := M.transport t a w
  exact Fintype.sum_equiv e _ _ (fun i => congrArg v (he i))

/-- Choose a twist separately for each odd determinant. All targets
of one source have that same determinant, hence use the same twist. -/
theorem extend_upper {ι : F ↪ O} (hs : M.Supported ι)
    (C : M.Counts D h) (H : D.Valid q u) (S : D.Solves d p)
    (hq : 0 < q) (hu : IsUnit ((q:R)+1)) :
    ∃ v : O → R, (∀ (t : T) y, y ∉ Set.range ι → v (t +ᵥ y) = 0) ∧
      ∀ a w, (∑ i, v (M.upper a w i)) = -d a * h w := by
  let j (c : T) := (C.representatives c).choose
  let t (c : T) := (C.representatives c).choose_spec.choose
  have rep (c : T) : c + 2 • t c = D.b (j c) := (C.representatives c).choose_spec.choose_spec
  let V (j : Bool) (y : O) := Target.value q (D.z j) (D.B p hu j) (M.shape j y)
  let v (y : O) := V (j (M.detOdd y)) (t (M.detOdd y) +ᵥ y)
  refine ⟨v,?_,?_⟩
  · intro s y hy
    dsimp only [v,V]
    rw [vadd_vadd,hs _ _ _ hy]
    rfl
  · intro a w
    let c := M.detEven w + a
    have hw : M.detEven (t c +ᵥ w) + a = D.b (j c) := by
      rw [M.twist_det,add_right_comm]
      exact rep c
    simp only [v,M.upper_det]
    rw [M.transport_sum (V (j c)) a w (t c)]
    exact (M.upper_sum C H S hq hu (j c) a _ hw).trans (by rw [C.invariant])

/-- Average over all degree-zero twists, including the stabilizers of
the chosen determinants. The central sign converts the upper sum into
the normalized lower Hecke action. -/
theorem bridge {ι : F ↪ O} (hs : M.Supported ι)
    (C : M.Counts D h) (H : D.Valid q u) (S : D.Solves d p)
    (hq : 0 < q) (hu : IsUnit ((q:R)+1)) (hT : IsUnit (Fintype.card T:R)) :
    ∃ v : O → R, (∀ y, y ∉ Set.range ι → v y = 0) ∧
      (∀ (t : T) y, v (t +ᵥ y) = v y) ∧
      ∀ a w, -(∑ i, v (M.upper a w i)) = d a * h w := by
  obtain ⟨v,hv,he⟩ := M.extend_upper hs C H S hq hu
  let avg (y : O) := (hT.unit⁻¹).val * ∑ t : T, v (t +ᵥ y)
  refine ⟨avg,?_,?_,?_⟩
  · intro y hy
    unfold avg
    rw [Finset.sum_eq_zero (fun t _ => hv t y hy),mul_zero]
  · intro t y
    unfold avg
    apply congrArg (_ * ·)
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun s => congrArg v (vadd_vadd s t y))
  · intro a w
    have ht (t : T) : (∑ i, v (t +ᵥ M.upper a w i)) = -d a * h w := by
      rw [M.transport_sum,he,C.invariant]
    have hi := Units.inv_mul hT.unit
    rw [hT.unit_spec] at hi
    simp only [avg,← Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_congr rfl (fun t _ => ht t),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hi,one_mul,neg_mul,neg_neg]

/-- The first coordinate counts twists by the fixed degree-one line.
An even or odd normalized class therefore has degree 2m or 2m+1. -/
abbrev Graded (E O : Type*) := ℤ × (E ⊕ O)

def twist (n : ℤ) (t : T) (x : Graded E O) : Graded E O :=
  (n+x.1, Sum.map (t +ᵥ ·) (t +ᵥ ·) x.2)

def liftOdd (v : O → R) : Graded E O → R
  | (_, .inl _) => 0
  | (m, .inr y) => ((-1:Rˣ)^m).val * v y

def liftEven (h : E → R) : Graded E O → R
  | (m, .inl w) => ((-1:Rˣ)^m).val * h w
  | (_, .inr _) => 0

/-- On even sources a lower modification is the upper modification
twisted by -[a]. The odd-source list may be arbitrary for odd-supported
functions because all its targets have even degree. -/
def lower (odd : T → O → Fin (q+1) → E) (a : T) (i : Fin (q+1)) :
    Graded E O → Graded E O
  | (m, .inl w) => (m-1, .inr ((-a) +ᵥ M.upper a w i))
  | (m, .inr y) => (m, .inl (odd a y i))

def hecke (odd : T → O → Fin (q+1) → E) (a : T)
    (v : Graded E O → R) (x : Graded E O) : R :=
  ∑ i, v (M.lower odd a i x)

/-- The operator relation in every degree, with finite support in
normalized degrees zero and one and the central sign for every twist. -/
theorem operator_relation [Finite F] {ι : F ↪ O} (hs : M.Supported ι)
    (C : M.Counts D h) (H : D.Valid q u) (S : D.Solves d p)
    (hq : 0 < q) (hu : IsUnit ((q:R)+1)) (hT : IsUnit (Fintype.card T:R))
    (odd : T → O → Fin (q+1) → E) :
    ∃ v : Graded E O → R, (Function.support (fun x => v (0,x))).Finite ∧
      (∀ (n : ℤ) (t : T) x, v (twist n t x) = ((-1:Rˣ)^n).val * v x) ∧
      ∀ a, M.hecke odd a v = d a • liftEven h := by
  obtain ⟨v,hv,ht,he⟩ := M.bridge hs C H S hq hu hT
  refine ⟨liftOdd v,?_,?_,?_⟩
  · refine (Set.finite_range (fun f : F => (Sum.inr (ι f) : E ⊕ O))).subset ?_
    rintro (w|y) hy
    · exact (hy rfl).elim
    · by_cases hm : y ∈ Set.range ι
      · obtain ⟨f,rfl⟩ := hm
        exact ⟨f,rfl⟩
      · exact (hy (by simp [liftOdd,hv y hm])).elim
  · rintro n t ⟨m,w|y⟩
    · simp [twist,liftOdd]
    · simp [twist,liftOdd,zpow_add,ht,mul_assoc]
  · intro a
    funext x
    rcases x with ⟨m,w|y⟩
    · have sign : ((-1:Rˣ)^(m-1)).val = -((-1:Rˣ)^m).val := by
        rw [sub_eq_add_neg,zpow_add,zpow_neg_one]
        simp
      simp only [hecke,lower,liftOdd,ht,← Finset.mul_sum,Pi.smul_apply,smul_eq_mul,liftEven]
      rw [sign,neg_mul,← mul_neg,he,mul_left_comm]
    · simp [hecke,lower,liftOdd,liftEven]

end Modifications

end BinaryCircle
