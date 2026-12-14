import BinaryCircle.BoundaryProfile
import BinaryCircle.Other

/-!
# From pointwise flags to the multiset of modification targets

A parameter gives either a stable target or an unstable one. In the
latter case the projective map has rank one and a unique rational image
line. Its circle direction counts the omitted stable value at that line.
This gives the multiset identity with multiplicities, even when several
directions or targets coincide.
-/

namespace BinaryCircle

open Finset Boundary
open Multiset (replicate)

namespace Target.General

variable {T X A J : Type*} [Fintype T] [Fintype X] [Fintype A] [Fintype J]

omit [Fintype X] in
private theorem totals (test : T → A → Prop) [∀ t, DecidablePred (test t)]
    (e : T → ℕ) (he : ∀ t, e t = (univ.filter (test t)).card)
    (Y : T → Target T X) :
    (∑ t, replicate (e t) (Y t)) =
      ∑ a, ∑ t, if test t a then ({Y t} : Multiset (Target T X)) else 0 := by
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun a t =>
    if test t a then ({Y t} : Multiset (Target T X)) else 0)]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,sum_const,Multiset.nsmul_singleton,he]

omit [Fintype T] in
private theorem circles [DecidableEq X] (dir : A → X) (n : X → ℕ)
    (hn : ∀ x, n x = (univ.filter (fun a => dir a=x)).card) :
    (∑ x, replicate (n x) (.stable x : Target T X)) =
      ∑ a, ({.stable (dir a)} : Multiset (Target T X)) := by
  rw [← sum_fiberwise univ dir (fun a => ({.stable (dir a)} : Multiset (Target T X)))]
  apply sum_congr rfl
  intro x _
  rw [hn,← Multiset.nsmul_singleton,← sum_const]
  exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])

omit [Fintype X] [Fintype A] in
private theorem single (test : T → Prop) [DecidablePred test]
    {t : T} (ht : test t) (h : ∀ x, test x → x=t) (Y : T → Target T X) :
    (∑ x, if test x then ({Y x} : Multiset (Target T X)) else 0) = {Y t} := by
  rw [sum_eq_single_of_mem t (mem_univ _),if_pos ht]
  exact fun x _ hx => if_neg fun he => hx (h x he)

omit [Fintype X] [Fintype T] in
private theorem enumerate (b : A ≃ J) (Y : J → Target T X) :
    (univ : Finset J).val.map Y = ∑ a, ({Y (b a)} : Multiset (Target T X)) := by
  rw [Fintype.sum_equiv b (fun a => ({Y (b a)} : Multiset (Target T X)))
    (fun j => ({Y j} : Multiset (Target T X))) (fun _ => rfl),Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

/-- The projective parameterization need only describe individual
targets. Injectivity of the boundary labels makes the rank-one
parameter determine its subline class, with no separate choice. -/
theorem of_parameters [DecidableEq X] (z : T → X) (hz : Function.Injective z)
    (n : X → ℕ) (e e' : T → ℕ) (dir : A → X)
    (test : T → A → Prop) [∀ t, DecidablePred (test t)]
    (hn : ∀ x, n x = (univ.filter (fun a => dir a=x)).card)
    (he : ∀ t, e t = (univ.filter (test t)).card)
    (hk : ∀ t a, test t a → dir a=z t)
    (b : A ≃ J) (Y : J → Target T X)
    (full : ∀ a, (∀ t, ¬test t a) → Y (b a) = .stable (dir a))
    (singular : ∀ t a, test t a → Y (b a) = if e' t=1 then .rational t else .outside t) :
    General z n e e' ((univ : Finset J).val.map Y) := by
  rw [General,enumerate b,circles dir n hn,
    totals test e he (fun t => .stable (z t)),
    totals test e he (fun t => if e' t = 1 then .rational t else .outside t),
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hs : ∃ t, test t a
  · obtain ⟨t,ht⟩ := hs
    have hu (x : T) (hx : test x a) : x=t := hz ((hk x a hx).symm.trans (hk t a ht))
    rw [single (fun t => test t a) ht hu (fun x => .stable (z x)),
      single (fun t => test t a) ht hu (fun x => if e' x=1 then .rational x else .outside x),
      hk _ _ ht,singular _ _ ht,add_comm]
  · have h := not_exists.mp hs
    simp only [if_neg (h _),full a h]

end Target.General

namespace Boundary.Semistable.Profile

variable {T Γ I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R] [Fintype T]
    {q : ℕ} {u : Rˣ} {A B : Semistable T Γ} {m m' : Γ → ℕ}
    {k K V Y J : Type*} [Field k] [Field K] [CharP K 2]
    [Fintype k] [Fintype K] [DecidableEq K] [AddCommGroup V] [AddCommGroup Y]
    [Module k V] [Module k Y] [FiniteDimensional k V] [Fintype J]
    {D : Data T Γ (Option K) I R} {ι : k →+* K} {v w : K × K}

/-- At a singular parameter the image label is forced by the vanishing
test for the composite. A rational splitting is tested by existence of
a nonzero section of the modified bundle. -/
theorem targets_plane (H : D.Valid q u) (P : A.Profile D m) (P' : B.Profile D m')
    (hs : ∀ t, A ≠ .self t true) (j : Bool) (hp : ∃ i : ℕ, q=2^i)
    (hk : Fintype.card k=q) (hK : Fintype.card K=q^2)
    (hn : ∀ a, Plane.combine ι v w a ≠ 0)
    (hV : Module.finrank k V=2)
    (F : T → k × k →ₗ[k] V) (G : T → V →ₗ[k] Y)
    (hF : ∀ t, Module.finrank k (F t).ker = m (D.ι t))
    (hG : ∀ t, Module.finrank k (G t).ker = m' (D.ι t))
    (hsep : ∀ t, ¬ Function.Injective (F t) → Disjoint (F t).range (G t).ker)
    (he : ∀ t a, G t (F t (vec a)) = 0 ↔ Plane.line (D.z j t) (Plane.combine ι v w a) = 0)
    (b : Option k ≃ J) (Z : J → Target T (Option K))
    (full : ∀ a, (∀ t, F t (vec a) ≠ 0) →
      Z (b a) = .stable (Plane.direction (Plane.combine ι v w a)))
    (singular : ∀ t a, F t (vec a) = 0 →
      Z (b a) = if m' (D.ι t) = 0 then .outside t else .rational t) :
    let n := (Plane.plane q v w).mult q
    Counts (D.z j) n (A.count q) (B.count q) ∧
      Target.General (D.z j) n (A.count q) (B.count q) ((univ : Finset J).val.map Z) := by
  classical
  have hc := P.counts_plane P' hs j hp hk hK hn hV F G hF hG hsep he
  have hcount (t : T) :
      A.count q t = (univ.filter (fun a => F t (vec a) = 0)).card := by
    rw [P.count_lines ((Nat.card_eq_fintype_card).trans hk) t _ (hF t),lines_eq]
  refine ⟨hc,Target.General.of_parameters _ (H.z_inj j) _ _ _
    (fun a => Plane.direction (Plane.combine ι v w a)) (fun t a => F t (vec a)=0)
    (Plane.counts hp hk hK hn) hcount ?_ b Z full ?_⟩
  · intro t a ha
    apply (Plane.direction_iff (hn a) _).mpr
    exact (he t a).mp (by rw [ha,map_zero])
  · intro t a ha
    have hpos : A.count q t ≠ 0 := by
      rw [hcount t]
      exact (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩).ne'
    have hcase := ((hc t).resolve_left (fun h => hpos h.1)).2.2
    rw [singular _ _ ha]
    by_cases h : m' (D.ι t)=0
    · simp [P'.count_eq,h]
    · have hnz : B.count q t ≠ 0 := by
        obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [P'.count_eq,hl,sum_range_succ']
        simp
      rw [if_neg h,if_pos (hcase.resolve_left hnz)]

end Boundary.Semistable.Profile

end BinaryCircle
