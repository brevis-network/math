import BinarySecant.Dual
import Mathlib.Tactic.Abel

/-!
# Symmetry of the mixed polarization

Only the rational subgroup is used here. For each rational label, three
other rational labels give three independent common zeros. The original
label lies off that plane, and fixes the scaling on both sides. Repeating
the argument in the other variable gives the identity on all vectors.
-/

namespace BinarySecant.Dual.Chart

variable {G K : Type*} [AddCommGroup G] [Field K] [CharP K 2]
    {C : Chart G K} {T : AddSubgroup G} {r s : G}
    {F J : M K →ₗ[K] M K}

theorem Presents.pair_zero (H : C.Presents r F) (H' : C.Presents s J) (t w : G) :
    pair (F (C.j t)) (J (C.j w)) = 0 ↔
      C.h (t+r) = C.h (w+s) ∨ C.h (t-r) = C.h (w-s) := by
  obtain ⟨a,ha,ea⟩ := H t
  obtain ⟨b,hb,eb⟩ := H' w
  rw [ea,eb,pair_scale,splitForm,splitForm,pair_seg,mul_eq_zero,
    or_iff_right (mul_ne_zero ha hb),mul_eq_zero,vector_wed_swap,vector_wed_swap]

theorem Presents.zero (H : C.Presents r F) (t : G) :
    qform (F (C.j t)) = 0 := by
  obtain ⟨a,_,ha⟩ := H t
  rw [ha,qform_smul,splitForm,qform_seg,mul_zero]

/-- Rational labels form a subgroup. The middle fibre sum is rational
but is not a double there. The shift interchanging the two outer
pencils is not rational. -/
structure Rational (C : Chart G K) (T : AddSubgroup G) : Prop where
  centre : C.b ∈ T
  outside : C.A ∉ T
  odd : ∀ x ∈ T, x+x ≠ C.b

omit [CharP K 2] in
theorem Rational.plus_out (H : C.Rational T) : C.b+C.A ∉ T :=
  fun h => H.outside (by simpa using T.sub_mem h H.centre)

omit [CharP K 2] in
theorem Rational.minus_out (H : C.Rational T) : C.b-C.A ∉ T :=
  fun h => H.outside (by simpa using T.sub_mem H.centre h)

omit [CharP K 2] in
theorem Rational.plus_inj (H : C.Rational T) {t w : G}
    (ht : t ∈ T) (hw : w ∈ T) (hne : t ≠ w) : C.u t ≠ C.u w :=
  fun h => H.plus_out (((C.plus t w).mp h).resolve_left hne ▸ T.add_mem ht hw)

omit [CharP K 2] in
theorem Rational.minus_inj (H : C.Rational T) {t w : G}
    (ht : t ∈ T) (hw : w ∈ T) (hne : t ≠ w) : C.v t ≠ C.v w :=
  fun h => H.minus_out (((C.minus t w).mp h).resolve_left hne ▸ T.add_mem ht hw)

theorem Rational.pair_ne (H : C.Rational T) {t w : G}
    (ht : t ∈ T) (hw : w ∈ T) (hne : t ≠ w) : pair (C.j t) (C.j w) ≠ 0 := by
  rw [j,j,point,point,pair_seg]
  exact mul_ne_zero (mt (vector_wed _ _).mp (H.plus_inj ht hw hne))
    (mt (vector_wed _ _).mp (H.minus_inj ht hw hne))

/-- A concrete frame for the comparison at a fixed rational label. -/
theorem Rational.at_label (B : C.Rational T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (hd : r+r ≠ s+s)
    (h : ∃ a ∈ T, a+a = r+s)
    {t : G} (ht : t ∈ T)
    {f g : M K →ₗ[K] K}
    (h₁ : f (C.j (t+r-s)) = g (C.j (t+r-s)))
    (h₂ : f (C.j (t+s-r)) = g (C.j (t+s-r)))
    (h₃ : f (C.j (C.b-t-r-s)) = g (C.j (C.b-t-r-s)))
    (h₄ : f (C.j t) = g (C.j t))
    (x : M K) : f x = g x := by
  let p := t+r-s
  let q := t+s-r
  let z := C.b-t-r-s
  have hp : p ∈ T := T.sub_mem (T.add_mem ht hr) hs
  have hq : q ∈ T := T.sub_mem (T.add_mem ht hs) hr
  have hz : z ∈ T := T.sub_mem (T.sub_mem (T.sub_mem B.centre ht) hr) hs
  have hn : r ≠ s := fun e => hd (by rw [e])
  have hpq : p ≠ q := by
    intro he
    apply hd
    calc
      _ = p - t + r + s := by dsimp [p]; abel
      _ = s+s := by rw [he]; dsimp [q]; abel
  have hpz : p ≠ z := by
    intro he
    apply B.odd _ (T.add_mem ht hr)
    calc
      _ = p + t + r + s := by dsimp [p]; abel
      _ = C.b := by rw [he]; dsimp [z]; abel
  have hqz : q ≠ z := by
    intro he
    apply B.odd _ (T.add_mem ht hs)
    calc
      _ = q + t + r + s := by dsimp [q]; abel
      _ = C.b := by rw [he]; dsimp [z]; abel
  let l := (linearPair (J (C.j t))).comp F
  have hl₁ : l (C.j p) = 0 :=
    (H.pair_zero H' p t).mpr (Or.inr (by congr 1; dsimp [p]; abel))
  have hl₂ : l (C.j q) = 0 :=
    (H.pair_zero H' q t).mpr (Or.inl (by congr 1; dsimp [q]; abel))
  have hl₃ : l (C.j z) = 0 := by
    apply (H.pair_zero H' z t).mpr
    left
    apply (C.middle _ _).mpr
    right
    dsimp [z]
    abel
  have hl₄ : l (C.j t) ≠ 0 := by
    obtain ⟨a,ha,he⟩ := h
    intro h₀
    rcases (H.pair_zero H' t t).mp h₀ with heq|heq
    · rcases (C.middle _ _).mp heq with h'|h'
      · exact hn (add_left_cancel h')
      · apply B.odd _ (T.add_mem ht ha)
        rw [show t+a+(t+a) = t+t+(a+a) by abel,he,← h']
        abel
    · rcases (C.middle _ _).mp heq with h'|h'
      · exact hn (sub_right_injective h')
      · apply B.odd _ (T.sub_mem ht ha)
        rw [show t-a+(t-a) = t+t-(a+a) by abel,he,← h']
        abel
  have hf := frame l (qform_seg _ _) (qform_seg _ _) (qform_seg _ _)
    (B.pair_ne hp hq hpq) (B.pair_ne hq hz hqz) (B.pair_ne hp hz hpz)
    hl₁ hl₂ hl₃ hl₄
  exact extend_frame hf h₁ h₂ h₃ h₄ x

theorem Rational.mixed_right (B : C.Rational T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (hd : r+r ≠ s+s)
    (h : ∃ a ∈ T, a+a = r+s)
    {t : G} (ht : t ∈ T) (x : M K) :
    pair (F x) (J (C.j t)) = pair (J x) (F (C.j t)) := by
  apply B.at_label H H' hr hs hd h ht (f:=(linearPair (J (C.j t))).comp F)
    (g:=(linearPair (F (C.j t))).comp J) _ _ _ _ x
  · exact ((H.pair_zero H' _ t).mpr (Or.inr (by congr 1; abel))).trans
      ((H'.pair_zero H _ t).mpr (Or.inl (by congr 1; abel))).symm
  · exact ((H.pair_zero H' _ t).mpr (Or.inl (by congr 1; abel))).trans
      ((H'.pair_zero H _ t).mpr (Or.inr (by congr 1; abel))).symm
  · exact ((H.pair_zero H' _ t).mpr
      (Or.inl ((C.middle _ _).mpr (Or.inr (by abel))))).trans
      ((H'.pair_zero H _ t).mpr
        (Or.inl ((C.middle _ _).mpr (Or.inr (by abel))))).symm
  · exact pair_comm _ _

theorem Rational.mixed (B : C.Rational T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (hd : r+r ≠ s+s)
    (h : ∃ a ∈ T, a+a = r+s) (x y : M K) :
    pair (F x) (J y) = pair (J x) (F y) := by
  have aux {t : G} (ht : t ∈ T) :
      (linearPair (J y)).comp F (C.j t) = (linearPair (F y)).comp J (C.j t) := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,linearPair_apply,linearPair_apply,
      pair_comm _ (J y),pair_comm _ (F y)]
    exact (B.mixed_right H H' hr hs hd h ht _).symm
  exact B.at_label H H' hr hs hd h (T.zero_mem)
    (f:=(linearPair (J y)).comp F) (g:=(linearPair (F y)).comp J)
    (aux (T.sub_mem (T.add_mem T.zero_mem hr) hs))
    (aux (T.sub_mem (T.add_mem T.zero_mem hs) hr))
    (aux (T.sub_mem (T.sub_mem (T.sub_mem B.centre T.zero_mem) hr) hs))
    (aux T.zero_mem) x

end BinarySecant.Dual.Chart

