import BinaryCircle.Comparison

/-!
# Comparing finite weighted incidence arrays

The only mixed products needed are those indexed by distinct,
nonopposite scalar positions. The row and column types may be
different, and the incidence arrays need no operator multiplication.
This comparison is independent of the source of the entries.
-/

namespace BinaryCircle.Gram

open BinaryHecke BinaryHecke.Old BinaryHermite
open BinaryHermite.OddHecke (reduce cross_rows)
open BinaryHermite.Square (remaining)
open _root_.Matrix

variable {R X Y I : Type*} [CommRing R] [Fintype Y]

/-- A weighted column product. -/
def entry (w : Y → R) (M N : Matrix Y X R) (x y : X) : R :=
  ∑ t, w t * M t x * N t y

/-- Weighted product of a column with the distinguished vector. -/
def against (w : Y → R) (M : Matrix Y X R) (H : Y → R) (x : X) : R :=
  ∑ t, w t * M t x * H t

variable [Fintype X]

theorem kills {w H : Y → R} {M : Matrix Y X R} (hk : ∀ x, against w M H x = 0) (p : X → R) :
    weighted w (M *ᵥ p) H = 0 := by
  calc
    _ = ∑ x, against w M H x * p x := by
      simp only [weighted_apply,against,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
      ring
    _ = 0 := by simp [hk]

theorem evaluate (w : Y → R) (M N : Matrix Y X R) (p r : X → R) :
    weighted w (M *ᵥ p) (N *ᵥ r) = ∑ x, ∑ y, entry w M N x y * p x * r y := by
  calc
    _ = ∑ t, ∑ x, ∑ y, w t * M t x * N t y * p x * r y := by
      simp only [weighted_apply,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      refine Fintype.sum_congr _ _ fun t => ?_
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun x => ?_
      rw [Finset.sum_comm]
      simp only [entry,Finset.sum_mul]

theorem mixed {w : Y → R} {M N : Matrix Y X R}
    (hc : ∀ x y, entry w M N x y = entry w N M x y) (p r : X → R) :
    weighted w (M *ᵥ p) (N *ᵥ r) = weighted w (N *ᵥ p) (M *ᵥ r) := by
  rw [evaluate,evaluate]
  simp only [hc]

variable {L : ℕ}
local notation "O" => ZMod (L^2)

/-- A single mixed Gram identity determines one scalar minor. -/
theorem minor [NeZero L] {w H : Y → O} {M N : Matrix Y X O}
    (hL : 1 < L) (hn : ∃ v : O, IsUnit v ∧ weighted w H H = (L:O)*v)
    (hM : ∀ x, against w M H x = 0) (hN : ∀ x, against w N H x = 0)
    (he : ∀ x y, entry w M N x y = entry w N M x y)
    {p r : X → ZMod L} {a b c d : ZMod L}
    (hp : M.map (reduce L) *ᵥ p = a • (reduce L ∘ H))
    (hp' : N.map (reduce L) *ᵥ p = b • (reduce L ∘ H))
    (hr : M.map (reduce L) *ᵥ r = c • (reduce L ∘ H))
    (hr' : N.map (reduce L) *ᵥ r = d • (reduce L ∘ H)) : a*d=b*c := by
  let A : Bool → Matrix Y X O := fun i => if i then N else M
  have annih (i : Bool) (u : X → O) : weighted w (A i *ᵥ u) H = 0 := by
    cases i
    · exact kills hM u
    · exact kills hN u
  have E : OddRows.Hyp (weighted w) (fun i => (A i).mulVecLin) H (L:O) := by
    refine ⟨annih,?_,?_,OddHecke.modulus_ne L hL,hn⟩
    · exact fun i z => (OddHecke.symmetric w H (A i *ᵥ z)).trans (annih i z)
    · intro i j x y
      cases i <;> cases j
      · rfl
      · exact mixed he x y
      · exact (mixed he x y).symm
      · rfl
  have aux₁ (i : Bool) :
      (A i).map (reduce L) *ᵥ p = (if i then b else a) • (reduce L ∘ H) :=
    by cases i; exact hp; exact hp'
  have aux₂ (i : Bool) :
      (A i).map (reduce L) *ᵥ r = (if i then d else c) • (reduce L ∘ H) :=
    by cases i; exact hr; exact hr'
  exact cross_rows E (d:=fun i => if i then b else a)
    (d':=fun i => if i then d else c) aux₁ aux₂ false true

/-- It suffices to compare distinct, nonopposite positions. -/
theorem compare [NeZero L] [Neg I]
    {w H : Y → O} {M : I → Matrix Y X O}
    (hL : 1 < L) (hn : ∃ v : O, IsUnit v ∧ weighted w H H = (L:O)*v)
    (hk : ∀ i x, against w (M i) H x = 0)
    (he : ∀ i j, i ≠ j → i ≠ -j → ∀ x y, entry w (M i) (M j) x y = entry w (M j) (M i) x y)
    {p r : X → ZMod L} {a b : I → ZMod L}
    (ha : ∀ i, a (-i) = a i) (hb : ∀ i, b (-i) = b i)
    (hp : ∀ i, (M i).map (reduce L) *ᵥ p = a i • (reduce L ∘ H))
    (hr : ∀ i, (M i).map (reduce L) *ᵥ r = b i • (reduce L ∘ H)) :
    OddPairing.Cross a b := by
  intro i j
  by_cases h : i = j
  · rw [h]
  by_cases h' : i = -j
  · rw [h',ha,hb]
  exact minor hL hn (hk i) (hk j) (he i j h h') (hp i) (hp j) (hr i) (hr j)

section Norm
variable {n a q d g : ℕ}

omit [Fintype X] in
/-- The exact norm follows from a scaled equation without any division
inside the incidence formulas. -/
theorem exact_norm (P : Square n a q d)
    {w H : Y → ZMod ((remaining n q)^2)}
    (hg : 0 < g) (hb : g ≤ 2*q)
    (he : ((q:ZMod ((remaining n q)^2))+1) * weighted w H H =
      2 * (g:ZMod ((remaining n q)^2)) * ((q:ZMod ((remaining n q)^2))-P.lift.u.val^2) * ((q:ZMod ((remaining n q)^2))-(P.lift.u⁻¹).val^2)) :
    ∃ v : ZMod ((remaining n q)^2), IsUnit v ∧ weighted w H H = (remaining n q:ZMod ((remaining n q)^2)) * v := by
  obtain ⟨v,hv,hve⟩ := P.lift.first
  obtain ⟨b,hb'⟩ := P.unit_q_add
  refine ⟨(b⁻¹).val * (2 * (g:ZMod ((remaining n q)^2)) * v * ((q:ZMod ((remaining n q)^2))-(P.lift.u⁻¹).val^2)),
    (b⁻¹).isUnit.mul (((P.unit_two.mul (P.square_unit hg hb)).mul hv).mul P.lift.second),?_⟩
  rw [← hb',hve] at he
  calc
    _ = (b⁻¹).val * (b.val * weighted w H H) := by rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [he]; ring

end Norm
section Comparison
variable {T Γ J : Type*} [AddCommGroup T] [AddCommGroup Γ] [Neg I]
  {n a q d : ℕ} (P : Square n a q d)
  (D : Data T Γ X J (ZMod (remaining n q))) (index : I → T)

/-- Comparison is needed only on the indicated scalar coordinates.
Neither injectivity of the indexing map nor surjectivity onto T is
required. -/
def Controls {L : ℕ} (B : Data T Γ X J (ZMod L)) (i : I → T) : Prop :=
  ∀ v p v' p', B.Solves v p → B.Solves v' p' → OddPairing.Cross (v ∘ i) (v' ∘ i)

local notation "Z" => ZMod ((remaining n q)^2)

/-- A sufficient criterion expressed entirely in terms of finite
incidence arrays, column products and the scaled norm. -/
theorem controls (hL : 1 < remaining n q) (j : Bool) (g : ℕ) (hg : 0 < g)
    (hb : g ≤ 2*q) (hn : ∀ i, index (-i) = -index i) (w H : Y → Z)
    (M : I → _root_.Matrix Y X Z)
    (norm : ((q:Z)+1) * weighted w H H =
      2 * (g:Z) * ((q:Z)-P.lift.u.val^2) * ((q:Z)-(P.lift.u⁻¹).val^2))
    (orthogonal : ∀ i x, against w (M i) H x = 0)
    (swap : ∀ i k, i ≠ k → i ≠ -k → ∀ x y, entry w (M i) (M k) x y = entry w (M k) (M i) x y)
    (row : ∀ v p, D.Solves v p → ∀ i, (M i).map (reduce (remaining n q)) *ᵥ p j =
      v (index i) • (reduce (remaining n q) ∘ H)) : Controls D index := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  intro v p v' p' h h'
  exact compare hL (exact_norm P hg hb norm) orthogonal swap
    (fun i => by simp only [Function.comp_apply,hn,h.even])
    (fun i => by simp only [Function.comp_apply,hn,h'.even])
    (row v p h) (row v' p' h')

omit [Neg I] [Fintype Y] in
theorem Controls.full {L : ℕ} {B : Data T Γ X J (ZMod L)} {i : I → T}
    (H : Controls B i) (onto : Function.Surjective i) : B.Crosses := by
  intro v p v' p' hv hv' x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact H _ _ _ _ hv hv' a b

end Comparison
end BinaryCircle.Gram
