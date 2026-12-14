import BinarySecant.GeoOrbit
import BinarySecant.MatchThree

/-!
# Three common directions from a reversed special pair

The two forms evaluated along the special pencil have the same
set of geometric roots when they are proportional. Conversely, a
norm-fibre parameter gives three common distinct first directions.
The three-direction criterion proves proportionality without any
assumption on contact multiplicities.
-/

namespace BinarySecant.Geo.Pencil

open BinaryCircle.Plane

variable {G Y : Type*} [AddCommGroup G] {K : Type*} [Field K]

/-- The form evaluated at v(t) and v(t−A) detects the union of the
two rulings through the corresponding point. -/
def Detects (B : Pencil G Y) (v : G → Option K) (r : G) (x : Y) (F : Raw K) : Prop :=
  ∀ t, F.eval (v t) (v (t-B.A)) = 0 ↔ B.seen r x t

variable {B : Pencil G Y} {v : G → Option K} {r s t : G} {x y : Y}
  {F H : Raw K}

theorem agree (hf : B.Detects v r x F) (hg : B.Detects v s y H) (he : similar F H) :
    ∀ u, B.seen r x u ↔ B.seen s y u := by
  intro u
  obtain ⟨a,ha,rfl⟩ := he
  rw [← hf u,← hg u,Raw.scale_eval,mul_eq_zero,or_iff_right ha]

theorem flip_sub (ht : B.norm t) (r s : G) (hr : B.σ r = r) (hs : B.σ s = s) :
    B.flip (t+(r-s)) = t+(s-r) := by
  have h := norm_iff.mp ht
  rw [flip] at h
  calc
    _ = B.b - B.σ t - (r-s) := by
      rw [flip,map_add,map_sub,hr,hs]
      abel
    _ = _ := by rw [h]; abel

theorem sum_ne (hr : B.σ r = r) (hr4 : 4 • r ≠ 0) : B.b + B.A + 2 • r ≠ B.b := by
  intro h
  have h₁ := flip_pair_sum (t := 0) (w := B.b) hr ((zero_add _).trans h.symm)
  rw [flip,flip,map_zero,B.sb,sub_zero,sub_self,add_zero] at h₁
  have h₂ : (2 • r : G) = -(2 • r : G) :=
    add_left_cancel ((h.trans h₁).trans (sub_eq_add_neg _ _))
  apply hr4
  rw [show (4 : ℕ) = 2+2 by decide,add_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr h₂

/-- The two translates w,w' in the two fibres are exchanged by R.
Their respective mates are the very same point. -/
theorem shared_mate (B : Pencil G Y) (t r s : G) :
    B.mate r (t+(r-s)) = B.mate s (t+(s-r)) := by
  unfold mate
  abel

private theorem opposite_ne {w w' : G} (hr : B.σ r = r) (hr4 : 4 • r ≠ 0)
    (hx : B.Rational x) (hw : B.f (w-r) = x) (hR : B.flip w = w') (h : w ≠ w') :
    w' ≠ B.mate r w := by
  intro he
  have h₁ : B.f (B.flip w - r) = x := by rw [hR,he]; exact mate_label hw
  exact h ((no_neighbours hr hr4 hx hw h₁).symm.trans hR)

omit [Field K] in
/-- Three distinct input directions, each giving the very same output
for the two graphs. -/
theorem three_directions (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0)
    (hdiff : 2 • (r-s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    (hv : ∀ a b, v a = v b ↔ a = b ∨ a+b = B.b)
    (ht : B.norm t) (hnt : t + t ≠ B.b)
    (htx : x = B.f (t-s)) (hty : y = B.f (t-r)) :
    ∃ i j k, v i ≠ v j ∧ v i ≠ v k ∧ v j ≠ v k ∧
      (B.seen r x i ∧ B.seen s y i) ∧
      (B.seen r x j ∧ B.seen s y j) ∧
      (B.seen r x k ∧ B.seen s y k) := by
  let w := t+(r-s)
  let w' := t+(s-r)
  have ht₁ : B.f (w-r) = x := by rw [htx,show w-r=t-s by unfold w; abel]
  have ht₂ : B.f (w'-s) = y := by rw [hty,show w'-s=t-r by unfold w'; abel]
  have hf₁ : B.flip w = w' := flip_sub ht _ _ hr hs
  have hf₂ : B.flip w' = w := flip_sub ht _ _ hs hr
  have hne : w ≠ w' := by
    intro h
    apply hdiff
    rw [← show w-w'=2 • (r-s) by unfold w w'; abel,h,sub_self]
  have hm : B.mate r w = B.mate s w' := B.shared_mate _ _ _
  refine ⟨w,w',B.mate r w,?_,?_,?_,⟨Or.inl ht₁,Or.inr ?_⟩,
    ⟨Or.inr ?_,Or.inl ht₂⟩,⟨Or.inl (mate_label ht₁),Or.inl ?_⟩⟩
  · intro h
    apply hnt
    exact (show t+t=w+w' by unfold w w'; abel).trans (((hv _ _).mp h).resolve_left hne)
  · intro h
    have hk : w ≠ B.mate r w := by rw [hm]; exact opposite_ne hs hs4 hy ht₂ hf₂ (Ne.symm hne)
    exact sum_ne hr hr4 ((B.mate_sum _ _).symm.trans (((hv _ _).mp h).resolve_left hk))
  · intro h
    have hk := opposite_ne hr hr4 hx ht₁ hf₁ hne
    rw [hm] at h hk
    exact sum_ne hs hs4 ((B.mate_sum _ _).symm.trans (((hv _ _).mp h).resolve_left hk))
  · rwa [hf₁]
  · rwa [hf₂]
  · rw [hm]
    exact mate_label ht₂

variable [CharP K 2]

/-- Coincidence of the projectivities is equivalent to the reversed
pair of special points. The parameter is unique. -/
theorem coincidence (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0)
    (hdiff : 2 • (r-s) ≠ 0) (hsum : 2 • (r+s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    (hv : ∀ a b, v a = v b ↔ a = b ∨ a+b = B.b)
    (hnt : ∀ t, B.norm t → t+t ≠ B.b)
    (hf : B.Detects v r x F) (hg : B.Detects v s y H)
    (hF : singular F ≠ 0) (hH : singular H ≠ 0) :
    similar F H ↔ ∃! t, B.norm t ∧ x = B.f (t-s) ∧ y = B.f (t-r) := by
  constructor
  · intro he
    exact matching hr hs hr4 hs4 hdiff hsum hx hy (agree hf hg he)
  · rintro ⟨t,⟨ht,hx',hy'⟩,_⟩
    obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ :=
      three_directions hr hs hr4 hs4 hdiff hx hy hv ht (hnt t ht) hx' hy'
    have ht₀ (u : G) (hu : B.seen r x u ∧ B.seen s y u) :
        ∃ l, F.eval (v u) l = 0 ∧ H.eval (v u) l = 0 :=
      ⟨v (u-B.A),(hf u).mpr hu.1,(hg u).mpr hu.2⟩
    exact Match.three_similar hF hH hij hik hjk (ht₀ i hi) (ht₀ j hj) (ht₀ k hk)

end BinarySecant.Geo.Pencil

