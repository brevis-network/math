import BinarySecant.DualLines

/-!
# A common determinant on the quadric

The two intersection points on each ruling through a rational label
give a pair of common roots. A transverse ruling makes the scaling
constant the same on three of these lines. Quadratic interpolation
then extends it to the whole quadric without using a geometric
intersection theorem.
-/

namespace BinarySecant.Dual.Chart

variable {G K : Type*} [AddCommGroup G] [Field K] [CharP K 2]
    {C : Chart G K} {T : AddSubgroup G} {r s : G}
    {F J : M K →ₗ[K] M K}

def swap (C : Chart G K) : Chart G K where
  b := C.b
  A := -C.A
  u := C.v
  v := C.u
  h := C.h
  plus t w := by rw [C.minus,sub_eq_add_neg]
  minus t w := by rw [C.plus,sub_neg_eq_add]
  middle := C.middle

omit [CharP K 2] in
theorem Rational.swap (H : C.Rational T) : C.swap.Rational T :=
  ⟨H.centre,fun he => H.outside (T.neg_mem_iff.mp he),H.odd⟩

omit [CharP K 2] in
theorem Presents.swap (H : C.Presents r F) : C.swap.Presents r (F.comp transpose) := by
  intro t
  rw [LinearMap.comp_apply,j,point,transpose_seg]
  exact H t

omit [CharP K 2] in
/-- The first other point on the same ruling is not rational. -/
theorem Rational.mate_out (B : C.Rational T) {t : G} (ht : t ∈ T) :
    C.b+C.A-t ∉ T := by
  intro h
  exact B.plus_out (by simpa using T.add_mem h ht)

omit [CharP K 2] in
/-- Along the ruling of the first pencil through a rational point,
the two roots have different second coordinates from each other
and from all other rational second coordinates. -/
theorem Rational.transverse (B : C.Rational T) (hA : C.A+C.A ∉ T)
    {t w : G} (ht : t ∈ T) (hw : w ∈ T) : C.v w ≠ C.v (C.b+C.A-t) := by
  intro he
  rcases (C.minus _ _).mp he with h|h
  · exact B.mate_out ht (h ▸ hw)
  · apply hA
    have e : C.A+C.A = t-w := by
      calc
        C.A+C.A = C.A + (C.b-(C.b-C.A)) := by abel
        _ = t-w := by rw [← h]; abel
    exact e.symm ▸ T.sub_mem ht hw

theorem Rational.mate_pair (B : C.Rational T) (H : C.Presents r F)
    (hr : r ∈ T) {t : G} (ht : t ∈ T) :
    pair (F (C.j t)) (F (C.j (C.b+C.A-t))) ≠ 0 := by
  have aux (x : G) (hx : x ∈ T) : C.h (t+x) ≠ C.h (C.b+C.A-t+x) := by
    intro he
    rcases (C.middle _ _).mp he with h|h
    · exact B.mate_out ht (add_right_cancel h ▸ ht)
    · apply B.outside
      rw [show C.A = -(x+x) by
        calc
          C.A = (t+x+(C.b+C.A-t+x))-C.b-(x+x) := by abel
          _ = -(x+x) := by rw [h]; abel]
      exact T.neg_mem (T.add_mem hx hx)
  intro he
  rcases (H.pair_zero H _ _).mp he with h|h
  · exact aux _ hr h
  · exact aux _ (T.neg_mem hr) (by simpa only [sub_eq_add_neg] using h)

/-- The relative scale on one ruling. -/
theorem Rational.first (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J) (hs : s ∈ T)
    {t : G} (ht : t ∈ T) :
    ∃ c : K, (∀ y : V K, qform (F (seg (vector (C.u t)) y)) =
      c * qform (J (seg (vector (C.u t)) y))) ∧
      ∀ w ∈ T, w ≠ t → qform (J (point (C.u t) (C.v w))) ≠ 0 := by
  let z := C.b+C.A-t
  let x := vector (C.v t)
  let y := vector (C.v z)
  let L := fixedLeft (vector (C.u t))
  have hy : L y = C.j z := by
    have hu : C.u t = C.u z := (C.plus _ _).mpr (Or.inr (by dsimp [z]; abel))
    dsimp [L,y,j,point]
    rw [hu]
  have hxy : wed x y ≠ 0 :=
    mt (vector_wed _ _).mp (B.transverse hA ht ht)
  obtain ⟨c,hc,hn⟩ := two_roots (F:=F.comp L) (J:=J.comp L) hxy
    (H.zero t) (by rw [LinearMap.comp_apply,hy,H.zero]) (H'.zero t)
    (by rw [LinearMap.comp_apply,hy,H'.zero])
    (by rw [LinearMap.comp_apply,LinearMap.comp_apply,hy]; exact B.mate_pair H' hs ht)
  refine ⟨c,hc,?_⟩
  intro w hw hw'
  exact hn (vector (C.v w))
    (mt (vector_wed _ _).mp (B.minus_inj hw ht hw'))
    (mt (vector_wed _ _).mp (B.transverse hA ht hw))

theorem Rational.second (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J) (hs : s ∈ T)
    {t : G} (ht : t ∈ T) :
    ∃ c : K, ∀ x : V K, qform (F (seg x (vector (C.v t)))) =
      c * qform (J (seg x (vector (C.v t)))) := by
  have hA' : C.swap.A+C.swap.A ∉ T := by
    change -C.A + -C.A ∉ T
    rw [← neg_add_rev,T.neg_mem_iff]
    exact hA
  obtain ⟨c,hc,_⟩ := B.swap.first hA' H.swap H'.swap hs ht
  refine ⟨c,fun x => ?_⟩
  simpa only [LinearMap.comp_apply,transpose_seg,Chart.swap] using hc x

/-- Matching at any other rational second coordinate makes the
two relative scales equal. -/
theorem Rational.align (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J) (hs : s ∈ T)
    {w : G} (hw : w ∈ T) {c : K}
    (hc : ∀ x : V K, qform (F (seg x (vector (C.v w)))) =
      c * qform (J (seg x (vector (C.v w)))))
    {t : G} (ht : t ∈ T) (hne : w ≠ t) (y : V K) :
    qform (F (seg (vector (C.u t)) y)) = c * qform (J (seg (vector (C.u t)) y)) := by
  obtain ⟨v,hv,hn⟩ := B.first hA H H' hs ht
  have e : v = c := mul_right_cancel₀ (hn w hw hne)
    ((hv (vector (C.v w))).symm.trans (hc _))
  rw [← e]
  exact hv y

/-- Intersecting the transverse ruling at b with the rulings at 0,r,2r
suffices to extend to all split-quadric vectors. -/
theorem Rational.det_scale (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (h₁ : r ≠ C.b) (h₂ : r+r ≠ 0) :
    ∃ c : K, ∀ x y : V K, qform (F (seg x y)) = c * qform (J (seg x y)) := by
  obtain ⟨c,hc⟩ := B.second hA H H' hs B.centre
  have h₀ : C.b ≠ 0 := fun he => B.odd _ T.zero_mem (by rw [he,zero_add])
  have hr₀ : r ≠ 0 := fun he => h₂ (by rw [he,zero_add])
  have hrr : r+r ≠ r := fun he => hr₀ (add_left_cancel (he.trans (add_zero _).symm))
  have h2r := T.add_mem hr hr
  refine ⟨c,fun x y => ?_⟩
  have base {t : G} (ht : t ∈ T) (hne : C.b ≠ t) :=
    B.align hA H H' hs B.centre hc ht hne y
  exact three_values (F:=F.comp (fixedRight y)) (J:=J.comp (fixedRight y))
    (mt (vector_wed _ _).mp (B.plus_inj T.zero_mem hr (Ne.symm hr₀)))
    (mt (vector_wed _ _).mp (B.plus_inj h2r T.zero_mem h₂))
    (mt (vector_wed _ _).mp (B.plus_inj h2r hr hrr))
    (base T.zero_mem h₀) (base hr (Ne.symm h₁))
    (base h2r (Ne.symm (B.odd r hr))) x

theorem Rational.product (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (h₁ : r ≠ C.b) (h₂ : r+r ≠ 0)
    (x y z w : V K) :
    qform (F (seg x y)) * qform (J (seg z w)) =
    qform (J (seg x y)) * qform (F (seg z w)) := by
  obtain ⟨c,hc⟩ := B.det_scale hA H H' hr hs h₁ h₂
  rw [hc,hc z w]
  ring

end BinarySecant.Dual.Chart

