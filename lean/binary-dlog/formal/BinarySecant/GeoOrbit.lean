import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Abel

/-!
# Coincidence of two translated pairs of conjugate rulings

The parameter curve is treated as an abelian group of geometric points.
The first pencil has fibre sum b + A. Its conjugate is recovered by
the permutation R(t) = b - σ(t).  The argument below needs only the
supports of the two pairs of degree-two fibres.  It also handles a
double geometric point without assuming that the fibres are reduced.
-/

namespace BinarySecant.Geo

variable {G Y : Type*} [AddCommGroup G]

/-- The first degree-two pencil, with rational centre b and anti-rational
shift A.  The conjugation σ acts on geometric points, and need not be an
involution there. -/
structure Pencil (G Y : Type*) [AddCommGroup G] where
  σ : G →+ G
  b : G
  A : G
  f : G → Y
  injective : Function.Injective σ
  sb : σ b = b
  sA : σ A = -A
  fibre : ∀ u v, f u = f v ↔ u = v ∨ u + v = b + A

namespace Pencil

variable (B : Pencil G Y)

/-- The mate of a parameter in the translated fibre. -/
def mate (r t : G) : G := B.b + B.A + 2 • r - t

/-- Conjugate a parameter and take its mate in the sum-b pencil. -/
def flip (t : G) : G := B.b - B.σ t

/-- The norm fibre. -/
def norm (t : G) : Prop := t + B.σ t = B.b

/-- A point in the first pencil defined over the quadratic field. -/
structure Rational (x : Y) : Prop where
  lift : ∃ t, B.f t = x
  stable : ∀ t, B.f t = x → B.f (B.σ (B.σ t)) = x

/-- The (set-theoretic) support of the four-point section attached to x. -/
def seen (r : G) (x : Y) (t : G) : Prop :=
  B.f (t - r) = x ∨ B.f (B.flip t - r) = x

variable {B} {r s t w u v : G} {x y : Y}

theorem norm_iff : B.norm t ↔ B.flip t = t := by
  rw [norm,flip,sub_eq_iff_eq_add,eq_comm]

theorem flip_inj : Function.Injective B.flip := by
  intro a b h
  exact B.injective (sub_right_inj.mp h)

theorem flip_twice (B : Pencil G Y) (t : G) :
    B.flip (B.flip t) = B.σ (B.σ t) := by
  rw [flip,flip,map_sub,B.sb]
  abel

theorem norm_stable (ht : B.norm t) : B.σ (B.σ t) = t := by
  rw [← B.flip_twice,norm_iff.mp ht,norm_iff.mp ht]

theorem pair_iff (B : Pencil G Y) (r t w : G) :
    B.f (t-r) = B.f (w-r) ↔ t = w ∨ t+w = B.b+B.A+2 • r := by
  rw [B.fibre,sub_left_inj]
  apply or_congr_right
  rw [← show t + w - 2 • r = t-r+(w-r) by abel,sub_eq_iff_eq_add]

theorem mate_sum (B : Pencil G Y) (r t : G) :
    t + B.mate r t = B.b+B.A+2 • r := by
  unfold mate
  abel

theorem mate_label (ht : B.f (t-r) = x) : B.f (B.mate r t-r) = x := by
  exact ((B.pair_iff r _ _).mpr (Or.inr ((add_comm _ _).trans (B.mate_sum r t)))).trans ht

theorem fibre_pair (ht : B.f (t-r) = x) (w : G) :
    B.f (w-r) = x ↔ w = t ∨ w = B.mate r t := by
  rw [← ht,B.pair_iff,mate,eq_sub_iff_add_eq]

theorem flip_pair_sum (hr : B.σ r = r) (h : t+w = B.b+B.A+2 • r) :
    B.flip t + B.flip w = B.b+B.A-2 • r := by
  calc
    _ = B.b+B.b-B.σ (t+w) := by rw [map_add,flip,flip]; abel
    _ = _ := by rw [h,map_add,map_add,map_nsmul,B.sb,B.sA,hr]; abel

theorem stable_twice (hr : B.σ r = r) (hx : B.Rational x)
    (ht : B.f (t-r) = x) : B.f (B.flip (B.flip t)-r) = x := by
  simpa only [flip_twice,map_sub,hr] using hx.stable (t-r) ht

/-- A fibre cannot contain two different successive R-images.  Indeed,
σ² preserves the fibre, so it would have to fix both points.  The sum
would then also be its conjugate under R, forcing 4r = 0. -/
theorem no_neighbours (hr : B.σ r = r) (hr4 : 4 • r ≠ 0) (hx : B.Rational x)
    (ht : B.f (t-r) = x) (hu : B.f (B.flip t-r) = x) : B.flip t = t := by
  by_contra he
  have h₁ := ((B.pair_iff r _ _).mp (ht.trans hu.symm)).resolve_left (Ne.symm he)
  have h₂ := ((B.pair_iff r _ _).mp
    (hu.trans (stable_twice hr hx ht).symm)).resolve_left
      (fun h => he (B.flip_inj h.symm))
  have h₃ := (flip_pair_sum hr h₁).symm.trans h₂
  have h₄ : (-(2 • r : G)) = (2 • r : G) := add_left_cancel
    ((sub_eq_add_neg (B.b+B.A) (2 • r)).symm.trans h₃)
  exact hr4 (by rw [show (4 : ℕ) = 2+2 by decide,add_nsmul]; exact add_eq_zero_iff_eq_neg.mpr h₄.symm)


/-- Even when either geometric fibre is a double point, matching the
supports in both directions also matches the mate under R. -/
theorem match_mate (ht : B.f (t-r) = x)
    (one : ∀ w, B.f (w-r) = x → B.f (B.flip w-s) = y)
    (two : ∀ w, B.f (w-s) = y → B.f (B.flip w-r) = x) :
    B.flip (B.mate r t) = B.mate s (B.flip t) := by
  have h₁ := one _ ht
  by_cases h : B.mate r t = t
  · have only (w) (hw : B.f (w-r) = x) : w = t := by
      simpa only [h,or_self] using (fibre_pair ht _).mp hw
    rw [h]
    exact B.flip_inj ((only _ (two _ h₁)).trans (only _ (two _ (mate_label h₁))).symm)
  · exact ((fibre_pair h₁ _).mp (one _ (mate_label ht))).resolve_left
      (fun he => h (B.flip_inj he))

/-- Disjoint translated fibres with matching four-point supports would
force opposite doubled shifts. -/
theorem common (hr : B.σ r = r) (hsum : 2 • (r+s) ≠ 0)
    (hx : B.Rational x) (he : ∀ t, B.seen r x t ↔ B.seen s y t) :
    ∃ t, B.f (t-r) = x ∧ B.f (t-s) = y := by
  by_contra none
  have one (w) (hw : B.f (w-r) = x) : B.f (B.flip w-s) = y :=
    ((he w).mp (Or.inl hw)).resolve_left (fun h => none ⟨w,hw,h⟩)
  have two (w) (hw : B.f (w-s) = y) : B.f (B.flip w-r) = x :=
    ((he w).mpr (Or.inl hw)).resolve_left (fun h => none ⟨w,h,hw⟩)
  obtain ⟨u,hu⟩ := hx.lift
  have hu' : B.f (u+r-r) = x := by rwa [add_sub_cancel_right]
  have h := flip_pair_sum hr (B.mate_sum r (u+r))
  rw [match_mate hu' one two,B.mate_sum] at h
  have h' : (2 • s : G) = -(2 • r : G) := add_left_cancel
    (h.trans (sub_eq_add_neg _ _))
  exact hsum (by rw [nsmul_add,h',add_neg_cancel])

/-- The two non-common translates must be conjugated mates. -/
theorem noncommon_flip (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0) (hdiff : 2 • (r-s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    (he : ∀ u, B.seen r x u ↔ B.seen s y u)
    (ht : B.f (t-r) = x) (ht' : B.f (t-s) = y) :
    B.flip (B.mate r t) = B.mate s t := by
  have hn : B.mate r t ≠ B.mate s t := by
    intro h
    have h' : (2 • r : G) = (2 • s : G) := add_left_cancel (sub_left_inj.mp h)
    exact hdiff (by rw [nsmul_sub,h',sub_self])
  have h₁ := (he _).mp (Or.inl (mate_label ht))
  have h₂ := (he _).mpr (Or.inl (mate_label ht'))
  rw [seen,fibre_pair ht',fibre_pair ht'] at h₁
  rw [seen,fibre_pair ht,fibre_pair ht] at h₂
  have h₃ : B.mate r t ≠ t := by
    intro h
    have h₀ : B.mate s t ≠ t := fun h' => hn (h.trans h'.symm)
    have hv : B.f (B.flip (B.mate s t)-s) = y := by
      have hh := h₂.resolve_left (not_or.mpr ⟨h₀,Ne.symm hn⟩)
      rw [hh.elim id (fun h' => h'.trans h)]
      exact ht'
    exact h₀ ((no_neighbours hs hs4 hy (mate_label ht') hv).symm.trans
      ((h₂.resolve_left (not_or.mpr ⟨h₀,Ne.symm hn⟩)).elim id (fun h' => h'.trans h)))
  refine (h₁.resolve_left (not_or.mpr ⟨h₃,hn⟩)).resolve_left ?_
  intro h
  exact h₃ ((no_neighbours hr hr4 hx (mate_label ht) (h.symm ▸ ht)).symm.trans h)


/-- The special point map at any active shift is injective on the
norm fibre.  The second coordinate is determined by the first. -/
theorem point_inj (hr : B.σ r = r) (hr4 : 4 • r ≠ 0)
    (ht : B.norm t) (hw : B.norm w) (he : B.f (t-r) = B.f (w-r)) : t = w := by
  rcases (B.pair_iff r t w).mp he with h|h
  · exact h
  have h' := flip_pair_sum hr h
  rw [norm_iff.mp ht,norm_iff.mp hw,h] at h'
  have hh : (2 • r : G) = -(2 • r : G) := add_left_cancel (h'.trans (sub_eq_add_neg _ _))
  exact (hr4 (by rw [show (4 : ℕ) = 2+2 by decide,add_nsmul]
                 exact add_eq_zero_iff_eq_neg.mpr hh)).elim

/-- Coincidence forces the reversed pair of special points. No
multiplicity or tangent data is required for this direction. -/
theorem matching (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0)
    (hdiff : 2 • (r-s) ≠ 0) (hsum : 2 • (r+s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    (he : ∀ u, B.seen r x u ↔ B.seen s y u) :
    ∃! t, B.norm t ∧ x = B.f (t-s) ∧ y = B.f (t-r) := by
  obtain ⟨p,hp,hp'⟩ := common hr hsum hx he
  have hf := noncommon_flip hr hs hr4 hs4 hdiff hx hy he hp hp'
  let t := B.mate r p - (r-s)
  have h₀ : B.norm t := by
    rw [norm_iff]
    calc
      _ = B.flip (B.mate r p) + (r-s) := by
        unfold flip t
        rw [map_sub,map_sub,hr,hs]
        abel
      _ = t := by rw [hf]; unfold t mate; abel
  have h₁ : B.f (t-s) = x := by
    rw [show t-s = B.mate r p-r by unfold t; abel]
    exact mate_label hp
  have h₂ : B.f (t-r) = y := by
    rw [show t-r = B.mate s p-s by unfold t mate; abel]
    exact mate_label hp'
  exact ⟨t,⟨h₀,h₁.symm,h₂.symm⟩,
    fun u hu => point_inj hr hr4 hu.1 h₀ (hu.2.2.symm.trans h₂.symm)⟩

end Pencil
end BinarySecant.Geo

