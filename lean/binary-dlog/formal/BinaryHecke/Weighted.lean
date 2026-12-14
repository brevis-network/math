import BinaryHecke.Old
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Signs, orbit weights and adjoints in the old-line argument

A normalized vertex may acquire a central scalar under a modification.
A signed difference is primitive whenever a path leads from a unit
coordinate to the outside of the support. For flagged bundles one has
to count directions with multiplicity, even if several directions yield
the same flagged isomorphism class. We derive the required weighted
pushforward from orbit-stabilizer and prove self-adjointness from a
reversing map on a weighted correspondence.
-/

namespace BinaryHecke.Old

variable {R : Type*} [CommRing R]

section Signed

variable [IsLocalRing R] {V E : Type*}

/-- The central scalar may depend on the edge. The argument only
needs that a unit product has a unit second factor. -/
theorem primitive_signed_edge (s t : E → V) (σ : E → R) (f : V → R)
    {x y : V} (hx : IsUnit (f x)) (hy : f y = 0)
    (hp : Relation.ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j) x y) :
    ∃ e, IsUnit (f (s e) - σ e * f (t e)) := by
  by_contra! hn
  have h : ∀ z, Relation.ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j) x z →
      IsUnit (f z) := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ he ih =>
      obtain ⟨e,rfl,rfl⟩ := he
      exact (IsUnit.mul_iff.mp (propagate ih (hn e))).2
  exact (h y hp).ne_zero hy

/-- Increasing instability gives the required path. The graph can be
restricted to the bounded support and its immediate neighbors. -/
theorem primitive_by_height (s t : E → V) (σ : E → R) (f : V → R)
    (a : V → ℤ) (B : ℤ) (hb : ∀ z, B < a z → f z = 0)
    (hs : ∀ z, a z ≤ B → ∃ e, s e = z ∧ a z < a (t e))
    {x : V} (hx : IsUnit (f x)) :
    ∃ e, IsUnit (f (s e) - σ e * f (t e)) := by
  have reach : ∀ n : ℕ, ∀ z, B < a z + (n:ℤ) →
      ∃ y, f y = 0 ∧ Relation.ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j) z y := by
    intro n
    induction n with
    | zero =>
      intro z hz
      exact ⟨z,hb z (by omega),.refl⟩
    | succ n ih =>
      intro z hz
      by_cases h : B < a z
      · exact ⟨z,hb z h,.refl⟩
      obtain ⟨e,he,he'⟩ := hs z (not_lt.mp h)
      obtain ⟨y,hy,hp⟩ := ih (t e) (by omega)
      exact ⟨y,hy,.head ⟨e,he,rfl⟩ hp⟩
  obtain ⟨y,hy,hp⟩ := reach (B+1-a x).toNat x (by omega)
  exact primitive_signed_edge s t σ f hx hy hp

end Signed

section Adjoints

variable {T S I : Type*} [CommRing T] [Algebra R T] [AddCommGroup S] [Module R S]

/-- Adjointness of commuting generators suffices on the whole algebra. -/
theorem adjoint_of_generators (B : LinearMap.BilinForm R S)
    (ρ : T →ₐ[R] Module.End R S) (v : I → T)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hadj : ∀ i x y, B (ρ (v i) x) y = B x (ρ (v i) y)) :
    ∀ t x y, B (ρ t x) y = B x (ρ t y) := by
  intro t
  have ht : t ∈ Algebra.adjoin R (Set.range v) := by rw [hgen]; exact Algebra.mem_top
  induction ht using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact hadj i
  | algebraMap r =>
    intro x y
    rw [ρ.commutes]
    change B (r • x) y = B x (r • y)
    rw [map_smul,LinearMap.smul_apply,map_smul]
  | add a b _ _ ha hb =>
    intro x y
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,ha,hb,
      LinearMap.add_apply,map_add]
  | mul a b _ _ ha hb =>
    intro x y
    rw [map_mul,Module.End.mul_apply,ha,hb,← Module.End.mul_apply,
      ← map_mul,mul_comm b a,map_mul]

end Adjoints

section Multiplicity

open MulAction

variable {D E V : Type*} [Fintype D] [DecidableEq E]

/-- The weight of a flagged isomorphism class is the weight of its
underlying bundle multiplied by the number of directions in its orbit.
Here G is the automorphism group of the underlying bundle, with the
same central quotient used in the flagged stabilizer. -/
theorem weight_of_orbit (G : Type*) [Group G] [Fintype G] [MulAction G D]
    [∀ d : D, Fintype (stabilizer G d)]
    (p : D → E) (w : E → R) (b : R)
    (ho : ∀ d d', p d' = p d ↔ d' ∈ orbit G d)
    (hu : IsUnit (Fintype.card G:R))
    (hw : ∀ d, (Fintype.card (stabilizer G d):R) * w (p d) =
      (Fintype.card G:R) * b) (d : D) :
    w (p d) = ((Finset.univ.filter fun x => p x = p d).card:R) * b := by
  classical
  have hcard : (Finset.univ.filter fun x => p x = p d).card = Fintype.card (orbit G d) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.setCongr (Set.ext (ho d)))
  have hprod : (Fintype.card (orbit G d):R) * (Fintype.card (stabilizer G d):R) =
      (Fintype.card G:R) := by
    rw [← Nat.cast_mul,card_orbit_mul_card_stabilizer_eq_card_group]
  rw [hcard]
  apply (IsUnit.mul_iff.mp (hprod.symm ▸ hu)).2.mul_left_cancel
  rw [hw,mul_left_comm,← mul_assoc,hprod]

variable [Fintype E] [DecidableEq V]

/-- Replace orbit weights by a sum over actual directions. -/
theorem weighted_pushforward (s : E → V) (v : V) (p : D → E)
    (w : E → R) (b : R) (g : E → R)
    (hs : ∀ d, s (p d) = v)
    (hw : ∀ e, s e = v → w e = ((Finset.univ.filter fun x => p x = e).card:R) * b) :
    (∑ e with s e = v, w e * g e) = b * ∑ d, g (p d) := by
  have hp : ∀ d ∈ Finset.univ, p d ∈ Finset.univ.filter (fun e => s e = v) :=
    fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs d⟩
  rw [← Finset.sum_fiberwise_of_maps_to hp (fun d => g (p d)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hg : ∑ d with p d = e, g (p d) = ∑ d with p d = e, g e :=
    Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2])
  rw [hw e (Finset.mem_filter.mp he).2,hg,Finset.sum_const,nsmul_eq_mul]
  ring

variable [Fintype V]

/-- Compute the two degeneracy pairings from the eigen-equation on
the directions themselves, retaining a possible normalization sign. -/
theorem signed_degeneracy (D : Type*) [Fintype D]
    (w : E → R) (b : V → R) (s t : E → V) (σ : E → R)
    (f : V → R) (a : R)
    (hp : ∀ v, f v ≠ 0 → ∃ p : D → E, (∀ d, s (p d) = v) ∧
      (∀ e, s e = v → w e = ((Finset.univ.filter fun x => p x = e).card:R) * b v) ∧
      (∑ d, σ (p d) * f (t (p d))) = a * f v) :
    weighted w (f ∘ s) (f ∘ s) = (Fintype.card D:R) * weighted b f f ∧
    weighted w (f ∘ s) (fun e => σ e * f (t e)) = a * weighted b f f := by
  constructor
  · apply weighted_fibers
    intro v hv
    obtain ⟨p,hs,hw,_⟩ := hp v hv
    rw [weighted_pushforward s v p w (b v) (f ∘ s) hs hw]
    simp only [Function.comp_apply,hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · apply weighted_fibers
    intro v hv
    obtain ⟨p,hs,hw,he⟩ := hp v hv
    rw [weighted_pushforward s v p w (b v) (fun e => σ e * f (t e)) hs hw,he]
    ring

end Multiplicity
section WeightedCorrespondence

variable {E C : Type*} [Fintype E] [Fintype C]

/-- The reverse of a signed Atkin-Lehner operation is its adjoint
when reversal preserves the signed incidence weights. -/
theorem signed_swap (w σ : E → R) (W : E ≃ E)
    (hw : Function.Involutive W) (h : ∀ e, w (W e) * σ (W e) = w e * σ e)
    (f g : E → R) :
    weighted w (fun e => σ e * f (W e)) g =
      weighted w f (fun e => σ e * g (W e)) := by
  rw [weighted_apply,weighted_apply]
  apply Fintype.sum_equiv W
  intro e
  rw [hw e]
  calc
    _ = w e * σ e * f (W e) * g e := by ring
    _ = _ := by rw [← h e]; ring

/-- Adjointness of a finite correspondence. The determinant sign in
the vertex weights and the central sign in the operator must be
included in the incidence weights before reversing the correspondence. -/
theorem correspondence_adjoint [DecidableEq E] (w : E → R) (a : C → R)
    (s t : C → E) (W : C ≃ C) (T : Module.End R (E → R))
    (hs : ∀ c, s (W c) = t c) (ht : ∀ c, t (W c) = s c)
    (ha : ∀ c, a (W c) = a c)
    (hop : ∀ f e, w e * T f e = ∑ c with s c = e, a c * f (t c))
    (f g : E → R) :
    weighted w (T f) g = weighted w f (T g) := by
  have expand (u v : E → R) :
      weighted w (T u) v = ∑ c, a c * u (t c) * v (s c) := by
    rw [weighted_apply,← Finset.sum_fiberwise _ s]
    apply Fintype.sum_congr
    intro e
    rw [hop,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
  have hswap : weighted w f (T g) = weighted w (T g) f := by
    rw [weighted_apply,weighted_apply]
    exact Fintype.sum_congr _ _ fun e => by ring
  rw [hswap,expand,expand]
  apply Fintype.sum_equiv W
  intro c
  rw [hs,ht,ha]
  ring

end WeightedCorrespondence

section Central

open MulAction

variable {G E : Type*} [Group G] [MulAction G E] [Fintype E]

/-- In normalized degree the remaining central twists have degree
zero. Their character is trivial. This is the indicator of the entire
central orbit, not of just one point of that orbit. -/
noncomputable def orbitIndicator (G : Type*) [Group G] [MulAction G E] (e : E) : E → R := by
  classical
  exact fun x => if x ∈ orbit G e then 1 else 0

omit [Fintype E] in
theorem orbitIndicator_invariant (e : E) (g : G) (x : E) :
    orbitIndicator (R:=R) G e (g • x) = orbitIndicator G e x := by
  have hiff : g • x ∈ orbit G e ↔ x ∈ orbit G e := by
    simp only [mem_orbit_iff]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨g⁻¹*a,by rw [mul_smul,ha,inv_smul_smul]⟩
    · rintro ⟨a,ha⟩
      exact ⟨g*a,by rw [mul_smul,ha]⟩
  by_cases hx : x ∈ orbit G e
  · simp only [orbitIndicator,if_pos hx,if_pos (hiff.mpr hx)]
  · simp only [orbitIndicator,if_neg hx,if_neg (mt hiff.mp hx)]

/-- Every summand on the orbit is identical. Its size is a unit by
orbit-stabilizer, so the orbit indicator has unit pairing. -/
theorem orbit_unit [Fintype G] (w f : E → R) (e : E)
    (hw : ∀ g : G, w (g • e) = w e) (hf : ∀ g : G, f (g • e) = f e)
    (hu : IsUnit (Fintype.card G:R)) (he : IsUnit (w e)) (he' : IsUnit (f e)) :
    IsUnit (weighted w f (orbitIndicator G e)) := by
  classical
  have hprod : (Fintype.card (orbit G e):R) * (Fintype.card (stabilizer G e):R) =
      (Fintype.card G:R) := by
    rw [← Nat.cast_mul,card_orbit_mul_card_stabilizer_eq_card_group]
  have hc := (IsUnit.mul_iff.mp (hprod.symm ▸ hu)).1
  have hs : weighted w f (orbitIndicator G e) =
      (Fintype.card (orbit G e):R) * (w e * f e) := by
    rw [weighted_apply]
    simp only [orbitIndicator,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have hh : (∑ x with x ∈ orbit G e, w x * f x) = ∑ x with x ∈ orbit G e, w e * f e := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨g,rfl⟩ := (Finset.mem_filter.mp hx).2
      rw [hw,hf]
    rw [hh,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype]
  exact hs.symm ▸ hc.mul (he.mul he')

end Central

end BinaryHecke.Old
