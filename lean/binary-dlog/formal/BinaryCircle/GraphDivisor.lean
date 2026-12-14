import BinaryCircle.Restrictions
import BinaryCircle.PlaneBaseChange

/-!
# The graph divisor from the individual fibers

Evaluating the factorization of the Frobenius-graph polynomial in
the function field gives the whole graph divisor. The root at infinity
cancels its own contribution to the pole term. This includes constant
affine polynomials and roots of full multiplicity.
-/

noncomputable section

namespace BinaryCircle.Weight

open Polynomial FreeAbelianGroup

variable {k L J Z : Type*} [Field k] [Field L] [Field J] [AddCommGroup Z]
  {q : ℕ} {rep : Jˣ → Z → Prop}

/-- Divisor identity for a function-field element, including its
nonvanishing as a rational function. -/
def Principal (rep : Jˣ → Z → Prop) (f : J) (W : Z) : Prop :=
  ∃ z : Jˣ, z.val = f ∧ rep z W

namespace Principal

omit [AddCommGroup Z] in
theorem of_unit {f : J} {W : Z} (h : Principal rep f W)
    (z : Jˣ) (hz : z.val = f) : rep z W := by
  obtain ⟨u,hu,hr⟩ := h
  rwa [show z = u from Units.ext (hz.trans hu.symm)]

omit [AddCommGroup Z] in
theorem ne_zero {f : J} {W : Z} (h : Principal rep f W) : f ≠ 0 := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.ne_zero

variable (hm : ∀ {f g W U}, rep f W → rep g U → rep (f*g) (W+U))
  (ho : Principal rep 1 0)

include hm in
theorem mul {f g : J} {W U : Z} (hf : Principal rep f W) (hg : Principal rep g U) :
    Principal rep (f*g) (W+U) := by
  obtain ⟨x,rfl,hx⟩ := hf
  obtain ⟨y,rfl,hy⟩ := hg
  exact ⟨x*y,rfl,hm hx hy⟩

include hm ho in
theorem pow {f : J} {W : Z} (hf : Principal rep f W) (n : ℕ) :
    Principal rep (f^n) (n • W) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact ho
  | succ n ih => rw [pow_succ,add_smul,one_smul]; exact mul hm ih hf

include hm ho in
theorem prod {ι : Type*} (s : Finset ι) {f : ι → J} {W : ι → Z}
    (hf : ∀ i, Principal rep (f i) (W i)) :
    Principal rep (∏ i ∈ s, f i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact ho
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact mul hm (hf i) ih

end Principal

section Graph

variable [Fintype k] [DecidableEq k]

theorem poly_product {p : k[X]} (hs : p.Splits) (ι : k →+* J) (x : J) :
    eval₂ ι x p = ι p.leadingCoeff * ∏ a : k, (x-ι a)^p.rootMultiplicity a := by
  have hfac : p = C p.leadingCoeff * ∏ a : k, (X-C a)^p.rootMultiplicity a := by
    refine hs.eq_prod_roots.trans ?_
    rw [Finset.prod_multiset_map_count]
    simp only [← count_roots]
    congr 1
    apply Finset.prod_subset (Finset.subset_univ _)
    intro a _ ha
    rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha),pow_zero]
  have h := congrArg (eval₂RingHom ι x) hfac
  simp only [map_mul,map_prod,map_pow,map_sub,coe_eval₂RingHom,eval₂_C,eval₂_X] at h
  exact h

omit [Fintype k] [DecidableEq k] in
theorem form_graph (B : Plane.Form q k) (ρ : k →+* L) (ι : L →+* J) (x : J) :
    form ι (B.raw.map ρ) x (x^q) = eval₂ (ι.comp ρ) x B.poly := by
  simp only [form,Plane.Raw.map,Plane.Form.raw,Plane.Form.poly,eval₂_add,eval₂_mul,
    eval₂_pow,eval₂_C,eval₂_X,RingHom.comp_apply,pow_succ]
  ring

variable [CharP k 2]

theorem graph_sum (B : Plane.Form q k) (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hk : Fintype.card k = q^2) (fiber : Option k → Z) :
    (∑ a : Option k, B.mult a • fiber a) - (q+1) • fiber none =
      ∑ a : k, B.poly.rootMultiplicity a • (fiber (some a)-fiber none) := by
  have he : (q+1) • fiber none = ∑ a : Option k, B.mult a • fiber none := by
    rw [← Finset.sum_smul,B.total hq hp hk]
  rw [he,← Finset.sum_sub_distrib,Fintype.sum_option]
  simp only [sub_self,zero_add,B.finite hq hp hk,smul_sub]

/-- The graph formula requires only the linear factors of the
degree-two map and the trivial divisor of a nonzero scalar. -/
theorem graph_principal (B : Plane.Form q k) (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hk : Fintype.card k = q^2) (ρ : k →+* L) (ι : L →+* J)
    (hm : ∀ {f g W U}, rep f W → rep g U → rep (f*g) (W+U))
    (hc : ∀ a : L, a ≠ 0 → Principal rep (ι a) 0)
    (x : J) (fiber : Option k → Z)
    (hf : ∀ a : k, Principal rep (x-ι (ρ a)) (fiber (some a)-fiber none)) :
    Principal rep (form ι (B.raw.map ρ) x (x^q))
      ((∑ a : Option k, B.mult a • fiber a) - (q+1) • fiber none) := by
  have ho : Principal rep 1 0 := by simpa only [map_one] using hc 1 one_ne_zero
  have hlead := hc (ρ B.poly.leadingCoeff) ((map_ne_zero_iff _ ρ.injective).mpr
    (leadingCoeff_ne_zero.mpr (B.poly_ne_zero hq)))
  rw [form_graph,poly_product (B.splits hq hp hk),graph_sum B hq hp hk]
  have hprod := Principal.prod hm ho Finset.univ
    (fun a : k => Principal.pow hm ho (hf a) (B.poly.rootMultiplicity a))
  have result := Principal.mul hm hlead hprod
  rw [zero_add] at result
  exact result

end Graph

variable {T Γ I R E₁ : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup E₁] {D : Data T Γ (Option k) I R} {emb : Γ →+ E₁} {π₁ : E₁ →+ E₁}
  [Fintype k] [DecidableEq k] [CharP k 2]

theorem DoubleCover.graph_divisor (P : DoubleCover D emb π₁ L q)
    (B : Plane.Form q k) (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) (hk : Fintype.card k = q^2)
    (ρ : k →+* L) (ι : L →+* J)
    {rep : Jˣ → FreeAbelianGroup E₁ → Prop}
    (hm : ∀ {f g W U}, rep f W → rep g U → rep (f*g) (W+U))
    (hc : ∀ a : L, a ≠ 0 → Principal rep (ι a) 0)
    (x : J) (j : Bool) (a : T) (i l : I)
    (hinf : P.infinity = none) (hB : ∀ y, D.mult j a i l y = B.mult y)
    (hf : ∀ t : k, Principal rep (x-ι (ρ t))
      ((P.fibers of).fiber j (some t)-(P.fibers of).poles j))
    (z : Jˣ) (hz : z.val = form ι (B.raw.map ρ) x (x^q)) :
    rep z ((P.fibers of).graph q j a i l) := by
  have h : (P.fibers of).poles j = (P.fibers of).fiber j none := by
    change (P.fibers of).fiber j P.infinity = _
    rw [hinf]
  simp only [Fibers.graph,Fibers.circleDiv,hB,h]
  simp only [h] at hf
  exact (graph_principal B hq hp hk ρ ι hm hc x ((P.fibers of).fiber j) hf).of_unit z hz


variable {E Z₀ K M F F₁ A H : Type*}
  [AddCommGroup E] [AddCommGroup Z₀] [CommGroup K] [CommGroup M]
  [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {ν : E₁ →+ E} {Q : E}
  {pt : E → Z₀} {div : F → Z₀} {div₁ : F₁ → FreeAbelianGroup E₁}
  {eval : F → K} {m : ℕ}
  {κ : H →+ E₁} {S : Source π Q pt div eval q m}
  {C₀ : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A M}
  {G : GeometricFunctions C₀ Jˣ} {inc : M → L} {V : Evaluation G inc}
  {P : DoubleCover D emb π₁ L q} {Y : H → E₁} {u : Rˣ}

/-- Given the fiber and plane-section calculations, the entire graph
calculation and both evaluations follow from one finite plane form. -/
theorem Coordinates.section_of_plane [CharP L 2]
    (A₀ : Coordinates V P Y) (h : D.Valid q u)
    (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i) (hs : ∀ i, π₁ (Y i) = Y i + emb D.A)
    (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) (hk : Fintype.card k = q^2)
    (ρ : k →+* L) (hl : ∀ x, P.label x = x.map ρ)
    (hc : ∀ a : L, a ≠ 0 → Principal G.rep (V.coeff a) 0)
    (j : Bool) (a : T) (i l : I)
    (hf : ∀ t : k, Principal G.rep (A₀.x j-V.coeff (ρ t))
      ((P.fibers of).fiber j (some t)-(P.fibers of).poles j))
    (B : Plane.Form q k) (hB : ∀ y, D.mult j a i l y = B.mult y)
    (hplane : ∀ z : Jˣ, z.val = form V.coeff (B.raw.map ρ) (A₀.x j) (A₀.y j) →
      G.rep z ((P.fibers of).plane j a i l)) :
    SectionData G.quadratic P Y inc j a i l := by
  classical
  have hinf : P.infinity = none := by
    have hv := P.infinity_eq
    rw [hl] at hv
    exact Option.map_eq_none_iff.mp hv
  have hx (x : Option k) : Plane.frob q (Plane.frob q (P.label x)) = P.label x := by
    rw [hl,Plane.frob_map,Plane.frob_map]
    cases x <;> simp only [Plane.frob,Option.map_none,Option.map_some,Plane.pow_twice hk]
  have hspec := B.raw_map_spec ρ hk
  exact A₀.section_data h hfr hy hs hp hx j a i l hspec.1 hspec.2.1
    (P.graph_divisor B hq hp hk ρ V.coeff G.mul hc (A₀.x j) j a i l hinf hB hf) hplane

end BinaryCircle.Weight
