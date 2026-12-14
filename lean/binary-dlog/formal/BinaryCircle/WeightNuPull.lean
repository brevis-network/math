import BinaryCircle.WeightMoves
import BinaryCircle.WeightPullOrders

/-!
# Pullback along the factor of the Lang map

Write νφ = λ. For a rational function f with divisor D the divisor
ν*D has degree and point sum zero. Choose a fixed generator g of this
divisor. The two functions φ*g and λ*f have the same divisor on the
original curve, hence differ by a fixed scalar. Rescale g by this
scalar and evaluate at a preimage under φ. This proves the required
pullback formula without identifying the invariant function field.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve BinaryHecke BinaryHecke.Model FreeAbelianGroup
open scoped WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]

section Compare

variable {W V : Affine L} [IsAlgClosed L] [W.IsElliptic]
  (σ : L ≃+* L) (hW : W.map σ.toRingHom = W) (hV : V.map σ.toRingHom = V)
  {ρ : V.FunctionField →+* W.FunctionField}

theorem align (hs : ∀ c, ρ (coefficient V c) = coefficient W c)
    {g : V.FunctionFieldˣ} {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup V.Point}
    (hg : Rep g Z) (hf : action σ hW f = f) (hfg : action σ hV g = g)
    (hρ : action σ hW (Units.map ρ.toMonoidHom g) = Units.map ρ.toMonoidHom g)
    (he : divisor (Units.map ρ.toMonoidHom g) = divisor f) :
    ∃ t : V.FunctionFieldˣ, Rep t Z ∧ action σ hV t = t ∧ Units.map ρ.toMonoidHom t = f := by
  have hd := (rep_divisor (Units.map ρ.toMonoidHom g)).1
  rw [he] at hd
  obtain ⟨c,hc⟩ := hd.ratio (rep_divisor f).1
  have hfix : Units.map σ.toRingHom c = c := by
    apply scalar_injective W
    apply mul_right_cancel (b := Units.map ρ.toMonoidHom g)
    rw [← action_constant σ hW,hc,← hf,← hc,map_mul,hρ]
  refine ⟨scalar V c * g,⟨hg.1.scale c,hg.2⟩,?_,?_⟩
  · rw [map_mul,action_constant,hfix,hfg]
  · have hm : Units.map ρ.toMonoidHom (scalar V c) = scalar W c :=
      Units.ext (hs c.val)
    rw [map_mul,hm,hc]

end Compare

theorem no_source_order {E : Type*} [AddCommGroup E] {τ : E →+ E} {P : E}
    (hP : τ (τ (τ (τ P))) ≠ P) (Z : Div τ) :
    coeff P (FreeAbelianGroup.map Subtype.val Z) = 0 := by
  classical
  induction Z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,map_zero]
  | of x =>
    rw [map_of_apply,coeff_point,if_neg]
    exact fun h => hP (h.symm ▸ x.property)
  | neg x ih => rw [map_neg,map_neg,ih,neg_zero]
  | add X Y hx hy => rw [map_add,map_add,hx,hy,add_zero]

namespace Isogeny

variable {k : Type*} [Field k] [Algebra k L] {A B C : k}
  [CharP k 2] [CharP L 2] [IsAlgClosed L]
  {p : Point L A C →+ Point L A B} {l : Point L A C →+ Point L A C}
  {ν : Point L A B →+ Point L A C} [Fintype ν.ker]
  {τ : Point L A C →+ Point L A C} {τ' : Point L A B →+ Point L A B}
  {ρ : ((curve A B)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField}
  {ξ : ((curve A C)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField}
  (H : Pulls p ρ) (G : Pulls l ξ) (hc : C ≠ 0) (hb : B ≠ 0)
  (hp : Function.Surjective p) (hl : ∀ x, ν (p x) = l x)
  (hs : Function.Surjective ν)

local notation "W" => ((curve A C)⁄L)
local notation "V" => ((curve A B)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)
local notation "GG" => Affine.FunctionField ((curve A B)⁄L)

set_option maxHeartbeats 600000 in
include H G hc hb hp hl in
theorem evaluated_pull {P : Point L A C} (hP : τ (τ (τ (τ P))) ≠ P)
    {Y : Point L A B} (hy : Y ≠ 0) (hY : ν Y = P) {g : GGˣ} {Z : Div τ}
    (hg : Rep g (pullDiv τ hs Z)) {f : FFˣ} {c : Lˣ}
    (hf : At (ev P (ne_zero_of_away hP)) f c)
    (he : Units.map ρ.toMonoidHom g = Units.map ξ.toMonoidHom f) :
    At (ev Y hy) g c := by
  have hno : Y ∉ (pullDiv τ hs Z).support := by
    rw [notMem_support_iff,pull_coeff,hY,no_source_order hP]
  obtain ⟨u,hu⟩ := hg.1.evaluates hy
    (fun x hx h => hno ((show x = Y from h) ▸ hx)) (ev_kernel hy)
  obtain ⟨T,hT⟩ := hp Y
  have ht : T ≠ 0 := fun h => hy (hT.symm.trans ((congrArg p h).trans (map_zero _)))
  have ht' : p T ≠ 0 := hT.symm ▸ hy
  have h₁ : l T = P := by rw [← hl,hT,hY]
  have ht'' : l T ≠ 0 := h₁.symm ▸ ne_zero_of_away hP
  have hu' : At (ev (p T) ht') g u := by simpa only [hT] using hu
  have hf' : At (ev (l T) ht'') f c := by simpa only [h₁] using hf
  have he₁ : At (ev T ht) (Units.map ρ.toMonoidHom g) u := H.regular hc hb ht ht' (g := g.val) (a := u.val) hu'
  have he₂ : At (ev T ht) (Units.map ξ.toMonoidHom f) c := G.regular hc hc ht ht'' (g := f.val) (a := c.val) hf'
  rw [he] at he₁
  rwa [← he₁.unique he₂]

omit [CharP k 2] [CharP L 2] in
include hl in
theorem same_divisor [(W).IsElliptic] [(V).IsElliptic]
    (hpord : ∀ U g, coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g))
    (hlord : ∀ U f, coeff U (divisor (Units.map ξ.toMonoidHom f)) = coeff (l U) (divisor f))
    {Z : Div τ} {f : FFˣ} {g : GGˣ}
    (hf : Rep f (FreeAbelianGroup.map Subtype.val Z)) (hg : Rep g (pullDiv τ hs Z)) :
    divisor (Units.map ρ.toMonoidHom g) = divisor (Units.map ξ.toMonoidHom f) := by
  apply equal_if_degree ((rep_divisor _).2.trans (rep_divisor _).2.symm)
  intro U _
  rw [hpord,hlord,hf.divisor_eq,hg.divisor_eq,pull_coeff,hl]

variable {q : ℕ} (σ : L ≃+* L)
  (hW : ((curve A C)⁄L).map σ.toRingHom = ((curve A C)⁄L))
  (hV : ((curve A B)⁄L).map σ.toRingHom = ((curve A B)⁄L))
  (hσ : ∀ z : L, σ z = z^q)
  (hτ : ∀ x y (h : ((curve A C)⁄L).Nonsingular x y),
    ∃ h' : ((curve A C)⁄L).Nonsingular (σ x) (σ y), τ (.some x y h) = .some _ _ h')
  (hτ' : ∀ x y (h : ((curve A B)⁄L).Nonsingular x y),
    ∃ h' : ((curve A B)⁄L).Nonsingular (σ x) (σ y), τ' (.some x y h) = .some _ _ h')
  (hi : Function.Injective τ) (hi' : Function.Injective τ')
  (hc₁ : ∀ U, p (τ U) = τ' (p U))
  (hc₂ : ∀ U, l (τ U) = τ (l U))
  (hν : ∀ U, ν (τ' U) = τ (ν U)) (hk : ∀ i : ν.ker, τ' i.val = i.val)

include H G hc hb hp hl hσ hτ hτ' hi hi' hc₁ hc₂ hν hk in
theorem pullback [(W).IsElliptic] [(V).IsElliptic] (hq : 1 < q)
    (hpord : ∀ U g, coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g))
    (hlord : ∀ U f, coeff U (divisor (Units.map ξ.toMonoidHom f)) = coeff (l U) (divisor f))
    {P : Point L A C} (hP : τ (τ (τ (τ P))) ≠ P)
    (Y : ν.ker → Point L A B) (hy : ∀ i, τ' (τ' (τ' (τ' (Y i)))) ≠ Y i)
    (hY : ν (Y 0) = P) :
    Pullback σ hW hV Y hy hP hs := by
  intro f
  have hr := rational.fixed_divisor σ hW hτ f
  have hd := rational.degree_zero f
  have hcl := (principal_source τ _).mp ⟨_,rational.rep f⟩
  obtain ⟨g,hg,hg'⟩ := principal_pull hs hν hk σ hV hσ hτ' hq _ hr hd hcl
  have he := same_divisor hl hs hpord hlord
    ((full_iff _ _ _).mpr ⟨rational.rep f,hd⟩) hg
  have hgfix := H.fixed hc hb σ hW hV hτ hτ' hi hi' hc₁ hg'
  have hffix := G.fixed hc hc σ hW hW hτ hτ hi hi hc₂ (rational.fixed f)
  obtain ⟨t,ht,hfix,he'⟩ := align σ hW hV H.1 hg hffix hg' hgfix he
  exact ⟨t,ht,hfix,evaluated_pull H G hc hb hp hl hs hP (ne_zero_of_away (hy 0)) hY ht
    (rational.at_raw hP f) he'⟩

end Isogeny
end BinaryCircle.Weight.Divisors.Weierstrass
