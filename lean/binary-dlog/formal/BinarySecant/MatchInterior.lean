import BinarySecant.Match

/-!
# Tangency compensates for coincident projective graphs

A special row has one entry in each interior column under consideration.
Its extra weight is the number of points of the affine line. The exchanged
incidence conditions identify a common special row with proportionality
in the opposite pair. Hence the mixed Gram entries are equal.
-/

namespace BinarySecant.Match

open BinaryCircle.Plane

variable {I N X R : Type*} [Fintype I] [DecidableEq I] [Fintype N]
  [DecidableEq X] [CommRing R]

/-- Extract the contribution of the tangent rows. -/
theorem special_terms (h : Rˣ) {S : Finset (I × I)} {s : N → I × I}
    (hs : Function.Injective s) (hS : S = Finset.univ.image s)
    (f g : I × I → R) {q : R} (wh : h.val = q + 1) :
    (∑ a, weight h S a * f a * g a) =
    (∑ a, f a * g a) + q * ∑ t, f (s t) * g (s t) := by
  calc
    _ = ∑ a, (f a * g a + q * (if a ∈ S then f a * g a else 0)) := by
      refine Fintype.sum_congr _ _ fun a => ?_
      by_cases ha : a ∈ S <;> simp [weight,ha,wh]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, hS, Finset.sum_image hs.injOn]

omit [Fintype I] [DecidableEq I] in
theorem unique_special {s : N → I × I} {x y : X} {P Q : N → X}
    (hP : Function.Injective P) {f g : I × I → R}
    (pf : ∀ t, f (s t) = if x = P t then 1 else 0)
    (pg : ∀ t, g (s t) = if y = Q t then 1 else 0)
    {J : Prop} [Decidable J] (sim : J ↔ ∃! t, x = P t ∧ y = Q t) :
    (∑ t, f (s t) * g (s t)) = if J then (1:R) else 0 := by
  classical
  by_cases hj : J
  · obtain ⟨t,⟨ht,ht'⟩,_⟩ := sim.mp hj
    rw [if_pos hj,Finset.sum_eq_single t]
    · simp [pf,pg,ht,ht']
    · intro b _ hb
      have hb' : x ≠ P b := fun he => hb (hP (he.symm.trans ht))
      simp [pf,hb']
    · simp
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hx : x = P t
    · have hy : y ≠ Q t := fun he =>
        hj (sim.mpr ⟨t,⟨hx,he⟩,fun b hb => hP (hb.1.symm.trans hx)⟩)
      simp [pg,hy]
    · simp [pf,hx]

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

omit [DecidableEq I] in
/-- Reindex the rational pencil by its projective coordinates. -/
theorem reindex (e : I ≃ Option K) {F G : Raw K}
    (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    [Decidable (similar F G)] {f g : I × I → R}
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg : ∀ a, g a = if G.eval (e a.1) (e a.2) = 0 then 1 else 0) :
    (∑ a, f a * g a) =
    baseline R (polar F G) (singular F * singular G) +
      if similar F G then (Fintype.card K:R) else 0 := by
  rw [← count F G hF hG,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (e.prodCongr e) _ _ (fun a => by simp [hf,hg])

/-- Mixed symmetry for two interior columns. The hypothesis about
special incidences is required in each of the two orientations. -/
theorem interior_base (e : I ≃ Option K) (h : Rˣ)
    {S : Finset (I × I)} {s : N → I × I}
    (hs : Function.Injective s) (hS : S = Finset.univ.image s)
    {x y : X} {P Q : N → X} (hP : Function.Injective P) (hQ : Function.Injective Q)
    {F G F' G' : Raw K}
    (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    (hF' : singular F' ≠ 0) (hG' : singular G' ≠ 0)
    (hb : baseline R (polar F G) (singular F * singular G) =
      baseline R (polar F' G') (singular F' * singular G'))
    {f g f' g' : I × I → R}
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg : ∀ a, g a = if G.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hf' : ∀ a, f' a = if F'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg' : ∀ a, g' a = if G'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (pf : ∀ t, f (s t) = if x = P t then 1 else 0)
    (pg : ∀ t, g (s t) = if y = Q t then 1 else 0)
    (pf' : ∀ t, f' (s t) = if x = Q t then 1 else 0)
    (pg' : ∀ t, g' (s t) = if y = P t then 1 else 0)
    (sim : similar F G ↔ ∃! t, x = Q t ∧ y = P t)
    (sim' : similar F' G' ↔ ∃! t, x = P t ∧ y = Q t)
    (wh : h.val = (Fintype.card K:R) + 1) :
    (∑ a, weight h S a * f a * g a) =
      ∑ a, weight h S a * f' a * g' a := by
  classical
  rw [special_terms h hs hS f g wh, special_terms h hs hS f' g' wh,
    unique_special hP pf pg sim',unique_special hQ pf' pg' sim,
    reindex e hF hG hf hg,reindex e hF' hG' hf' hg',hb]
  by_cases ha : similar F G <;> by_cases ha' : similar F' G' <;>
    simp [ha,ha']

/-- Mixed symmetry for two interior columns. The hypothesis about
special incidences is required in each of the two orientations. -/
theorem interior (e : I ≃ Option K) (h : Rˣ)
    {S : Finset (I × I)} {s : N → I × I}
    (hs : Function.Injective s) (hS : S = Finset.univ.image s)
    {x y : X} {P Q : N → X} (hP : Function.Injective P) (hQ : Function.Injective Q)
    {F G F' G' : Raw K}
    (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    (hF' : singular F' ≠ 0) (hG' : singular G' ≠ 0)
    (hp : polar F G = polar F' G')
    (hd : singular F * singular G = singular F' * singular G')
    {f g f' g' : I × I → R}
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg : ∀ a, g a = if G.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hf' : ∀ a, f' a = if F'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg' : ∀ a, g' a = if G'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (pf : ∀ t, f (s t) = if x = P t then 1 else 0)
    (pg : ∀ t, g (s t) = if y = Q t then 1 else 0)
    (pf' : ∀ t, f' (s t) = if x = Q t then 1 else 0)
    (pg' : ∀ t, g' (s t) = if y = P t then 1 else 0)
    (sim : similar F G ↔ ∃! t, x = Q t ∧ y = P t)
    (sim' : similar F' G' ↔ ∃! t, x = P t ∧ y = Q t)
    (wh : h.val = (Fintype.card K:R) + 1) :
    (∑ a, weight h S a * f a * g a) =
      ∑ a, weight h S a * f' a * g' a  := by
  exact interior_base e h hs hS hP hQ hF hG hF' hG' (by rw [hp,hd])
    hf hg hf' hg' pf pg pf' pg' sim sim' wh

/-- Mixed symmetry for two interior columns. The hypothesis about
special incidences is required in each of the two orientations. -/
theorem interior_scaled (e : I ≃ Option K) (h : Rˣ)
    {S : Finset (I × I)} {s : N → I × I}
    (hs : Function.Injective s) (hS : S = Finset.univ.image s)
    {x y : X} {P Q : N → X} (hP : Function.Injective P) (hQ : Function.Injective Q)
    {F G F' G' : Raw K}
    (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    (hF' : singular F' ≠ 0) (hG' : singular G' ≠ 0)
    (hp : polar F G = 0 ↔ polar F' G' = 0)
    (hd : singular F * singular G * (polar F' G')^2 =
      singular F' * singular G' * (polar F G)^2)
    {f g f' g' : I × I → R}
    (hf : ∀ a, f a = if F.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg : ∀ a, g a = if G.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hf' : ∀ a, f' a = if F'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (hg' : ∀ a, g' a = if G'.eval (e a.1) (e a.2) = 0 then 1 else 0)
    (pf : ∀ t, f (s t) = if x = P t then 1 else 0)
    (pg : ∀ t, g (s t) = if y = Q t then 1 else 0)
    (pf' : ∀ t, f' (s t) = if x = Q t then 1 else 0)
    (pg' : ∀ t, g' (s t) = if y = P t then 1 else 0)
    (sim : similar F G ↔ ∃! t, x = Q t ∧ y = P t)
    (sim' : similar F' G' ↔ ∃! t, x = P t ∧ y = Q t)
    (wh : h.val = (Fintype.card K:R) + 1) :
    (∑ a, weight h S a * f a * g a) =
      ∑ a, weight h S a * f' a * g' a  := by
  refine interior_base e h hs hS hP hQ hF hG hF' hG' ?_ hf hg hf' hg' pf pg pf' pg' sim sim' wh
  by_cases hzero : polar F G = 0
  · simp only [baseline,hzero,hp.mp hzero,if_true]
  · have hzero' := mt hp.mpr hzero
    have eq := (div_eq_div_iff (pow_ne_zero 2 hzero) (pow_ne_zero 2 hzero')).mpr hd
    simp only [baseline,if_neg hzero,if_neg hzero',eq]

end BinarySecant.Match
