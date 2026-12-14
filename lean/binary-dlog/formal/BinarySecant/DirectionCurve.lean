import BinarySecant.Direction

/-!
# The normalized pencil on the quadratic twist

The twist Frobenius in untwisted coordinates is negative q-Frobenius.
For a half H of any twist-rational point, the defect πH + H is killed
by 2. A single reciprocal descent handles the nonzero defect, including
the case where the half is rational on the untwisted curve.
-/

noncomputable section

namespace BinarySecant.Direction

open BinaryCircle BinaryCircle.Plane BinaryHecke BinaryHecke.Model

variable {k L : Type*} [Field k] [Fintype k] [Field L] [CharP L 2] [IsAlgClosed L]

open Polynomial in
/-- A quadratic parameter also when the half-point is rational on the
untwisted curve but not on the twist. -/
theorem parameter_exists {q : ℕ} (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) :
    ∃ z : L, z^q ≠ z ∧ (z^q)^q = z := by
  let p : L[X] := X^q - (X + 1)
  have hd : p.natDegree = q := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (by simp)) hq
  have hd' : p.degree ≠ 0 := by
    intro h
    have hz := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hd'
  have he : z^q = z+1 := by
    simpa only [p,IsRoot.def,eval_sub,eval_pow,eval_X,eval_add,eval_one,sub_eq_zero] using hz
  refine ⟨z, ?_, ?_⟩
  · rw [he]
    exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  · rw [he, Plane.add_pow hp,he,one_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero]

variable [Algebra k L] [DecidableEq L] [CharP k 2] {A C : k}

/-- The choice of the half H is arbitrary. -/
theorem twist_cover (hc : C ≠ 0) (H : Point L A C)
    (h : π L A C (2 • H) = -(2 • H)) :
    ∃ M : Mobius L, M.Quadratic (Fintype.card k) ∧
      ∀ t, cover M H (-(π L A C t)) = Plane.frob (Fintype.card k) (cover M H t) := by
  have hq := (Fintype.card_pos (α := k)).ne'
  let W := π L A C H + H
  have hW : 2 • W = 0 := by
    unfold W
    rw [smul_add, ← map_nsmul, h, neg_add_cancel]
  have he (t : Point L A C) :
      abscissa (-(π L A C t)-H) = abscissa (π L A C (t-H)+W) := by
    rw [← abscissa_neg (-(π L A C t)-H)]
    unfold W
    rw [map_sub]
    congr 1
    abel
  by_cases hw : W = 0
  · refine ⟨Mobius.id L, by simp [Mobius.Quadratic,Mobius.id,zero_pow (pow_ne_zero 2 hq)],?_⟩
    intro t
    rw [cover, cover, he, hw, add_zero, Mobius.id_apply, Mobius.id_apply,
      abscissa_frob, direction_bar hq]
  obtain ⟨n,_,hn⟩ := FiniteField.card k 2
  have hp : ∃ m : ℕ, Fintype.card k = 2^m := ⟨n,hn⟩
  obtain ⟨z,hz,hzq⟩ := parameter_exists (L := L) Fintype.one_lt_card hp
  let r := algebraMap k L (C^(Fintype.card k / 2))
  have hr : r ≠ 0 := (map_ne_zero_iff _ (algebraMap k L).injective).mpr (pow_ne_zero _ hc)
  have hrq : r^Fintype.card k = r := by unfold r; rw [← map_pow,FiniteField.pow_card]
  have hrc : r^2 = algebraMap k L C := by
    have hd : 2 ∣ Fintype.card k :=
      Nat.dvd_of_mod_eq_zero (FiniteField.even_card_of_char_two (ringChar.eq k 2))
    unfold r
    rw [← map_pow,← pow_mul,Nat.div_mul_cancel hd,FiniteField.pow_card]
  have hC : algebraMap k L C ≠ 0 := (map_ne_zero_iff _ (algebraMap k L).injective).mpr hc
  let M := Mobius.descent (Fintype.card k) r z hr hz
  refine ⟨M, Mobius.descent_quadratic hr hz hrq hzq, fun t => ?_⟩
  have htr := (M.direction_eq_iff (abscissa_ne_zero _)
    ((Mobius.reciprocal _ hC).apply_ne_zero (abscissa_ne_zero _))).mpr
    (abscissa_translate hC hw hW (π L A C (t-H)))
  rw [cover, cover, he, htr, abscissa_frob]
  unfold M
  rw [Mobius.descent_apply hp hC hr hz hrq hzq hrc,direction_smul hr,direction_bar hq]

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [Fintype I] {D : Data T Γ X I R} {ed : Γ →+ Point L A C}

/-- The rational pencil with a prescribed half of the fiber sum. -/
theorem realize_half (P : Pencil D) (hc : C ≠ 0) (hi : Function.Injective ed)
    (hs : ∀ t, ed (D.σ t) = -(π L A C (ed t)))
    (hI : Fintype.card I = Fintype.card k + 1)
    {H : Point L A C} (hH : 2 • H = ed (D.ι (D.b true))) :
    ∃ (M : Mobius L) (W : Direction D k (Point L A C) L ed (-π L A C)),
      M.Quadratic (Fintype.card k) ∧ W.ν = cover M H := by
  have ha : π L A C (2 • H) = -(2 • H) := by
    rw [hH]
    have h := hs (D.ι (D.b true))
    rw [Pencil.fixed] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  obtain ⟨M,hm,hf⟩ := twist_cover hc H ha
  obtain ⟨W,hw⟩ := descend (φ := -π L A C) P hi hs hI (cover M H)
    hf (fun t w => cover_fiber _ H t w hH)
  exact ⟨M,W,hm,hw⟩

/-- Existence of the explicit Möbius coordinate on the actual curve. -/
theorem realize (P : Pencil D) (hc : C ≠ 0) (hi : Function.Injective ed)
    (hs : ∀ t, ed (D.σ t) = -(π L A C (ed t)))
    (hI : Fintype.card I = Fintype.card k + 1) :
    ∃ (H : Point L A C) (M : Mobius L) (W : Direction D k (Point L A C) L ed (-π L A C)),
      2 • H = ed (D.ι (D.b true)) ∧ M.Quadratic (Fintype.card k) ∧ W.ν = cover M H := by
  have hb : ed (D.ι (D.b true)) ≠ 0 := by
    intro he
    have h := D.inj (hi (he.trans (by rw [map_zero,map_zero])))
    exact P.odd 0 (by rw [h, zero_add])
  obtain ⟨H,hH⟩ := half_point hc _ hb
  obtain ⟨M,W,hm,hw⟩ := realize_half P hc hi hs hI hH
  exact ⟨H,M,W,hH,hm,hw⟩

end BinarySecant.Direction

