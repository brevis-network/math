import BinaryCircle.WeightTranslate
import BinaryCircle.WeightFiberRep

/-!
# Source and kernel translations in the norm argument

These are the two concrete uses of the Weierstrass translation action.
The first translates by the fixed point in the Lang equation. The
second translates by every rational point of the kernel.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve BinaryHecke BinaryHecke.Model FreeAbelianGroup
open scoped WeierstrassCurve.Affine

theorem include_shift {E : Type*} [AddCommGroup E] {τ : E →+ E} {Q : E} (hQ : τ Q = Q)
    (Z : Div τ) : FreeAbelianGroup.map Subtype.val (shift hQ Z) =
      shifted Q (FreeAbelianGroup.map Subtype.val Z) := by
  have he : (FreeAbelianGroup.map Subtype.val).comp (shift hQ) =
      (shifted Q).comp (FreeAbelianGroup.map Subtype.val) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,shift,map_of_apply,map_of_apply,
      map_of_apply,shifted_point]
    rfl
  exact DFunLike.congr_fun he Z

namespace Translation

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C : k}
  [CharP k 2] [CharP L 2] [IsAlgClosed L] [DecidableEq L]
  (hc : C ≠ 0) {τ : Point L A C →+ Point L A C}

local notation "W" => ((curve A C)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)

theorem at_shift {P Q R : Point L A C} (h : P+Q=R) (hP : P ≠ 0) (hR : R ≠ 0)
    {f : FFˣ} {c : Lˣ} (hf : At (ev R hR) f c) :
    At (ev P hP) (Units.map (shift hc Q).toMonoidHom f) c := by
  subst R
  exact regular hc P Q hP hR f.val c.val hf

variable [Fintype k] (στ : L ≃+* L)
  (hw : ((curve A C)⁄L).map στ.toRingHom = ((curve A C)⁄L))
  (hσ : ∀ z : L, στ z = z ^ Fintype.card k) (hτ : τ = π L A C)

omit [CharP L 2] in
include hσ hτ in
theorem rational_fixed {Q : Point L A C} (hQ : τ Q = Q) {f : FFˣ}
    (hf : action στ hw f = f) :
    action στ hw (Units.map (shift hc Q).toMonoidHom f) = Units.map (shift hc Q).toMonoidHom f := by
  rw [hτ] at hQ
  exact shift_fixed hc στ hw Q (by rw [hσ,← x_frob,hQ]) (by rw [hσ,← y_frob,hQ])
    (by rw [hσ,← map_pow,FiniteField.pow_card]) hf

include hσ hτ hc in
theorem source {P Q : Point L A C} (hQ : τ Q = Q) (hP : τ (τ (τ (τ P))) ≠ P)
    (hP' : τ P ≠ 0) (hl : τ P = P+Q) : rational.Translate hQ hP hP' (action στ hw) := by
  intro f
  let g := Units.map (shift hc Q).toMonoidHom (rational.fn f)
  have he : Rep (rational.fn f) (FreeAbelianGroup.map Subtype.val (rational.divisor f)) :=
    (full_iff _ _ _).mpr ⟨rational.rep f,rational.degree_zero f⟩
  have hg : Rep g (FreeAbelianGroup.map Subtype.val
      (Divisors.shift hQ (rational.divisor f))) := by
    rw [include_shift]
    exact shift_rep hc Q he
  have hr := (full_iff _ _ _).mp hg
  refine ⟨⟨(g,Multiplicative.ofAdd _),hr.1,hr.2,
    rational_fixed hc στ hw hσ hτ hQ (rational.fixed f)⟩,rfl,?_⟩
  exact fun _ ht => at_shift hc hl.symm _ _ ht

include hσ hτ hc in
theorem target {B : k} {ν : Point L A C →+ Point L A B}
    (Y : ν.ker → Point L A C) (hy : ∀ i, τ (τ (τ (τ (Y i)))) ≠ Y i)
    (hk : ∀ i : ν.ker, τ i.val = i.val) (ht : ∀ i : ν.ker, Y 0 + i.val = Y i) :
    Isogeny.Translates (ν := ν) στ hw Y hy := by
  intro g i
  refine ⟨_,shift_rep hc i.val g.represents,
    rational_fixed hc στ hw hσ hτ (hk i) g.fixed,?_⟩
  exact at_shift hc (ht i) _ _ (At.at_value (g.represents.1.off_fourth (hy i) g.support))

end Translation
end BinaryCircle.Weight.Divisors.Weierstrass
