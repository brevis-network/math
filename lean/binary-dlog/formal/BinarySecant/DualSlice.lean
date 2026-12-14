import BinarySecant.DualEval

/-!
# A plane containing two rulings

We detect a union of rulings from point incidence alone. At most one
of the two degree-two fibres may collapse. If one does, the other
ruling supplies the crossing point, so no tangent jet is needed here.
-/

namespace BinarySecant.Dual

open BinaryCircle.Plane

variable {K : Type*} [Field K]

theorem point_ext {l : M K →ₗ[K] K} (h : ∀ x y : Option K, l (point x y) = 0) : l = 0 := by
  apply LinearMap.ext
  intro X
  have he : X = X 0 0 • point none none + X 0 1 • point none (some 0) +
      X 1 0 • point (some 0) none + X 1 1 • point (some 0) (some 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [point,seg,vector]
  calc
    _ = l (X 0 0 • point none none + X 0 1 • point none (some 0) +
        X 1 0 • point (some 0) none + X 1 1 • point (some 0) (some 0)) := congrArg l he
    _ = _ := by simp [h]

theorem nonzero_eval (F : M K →ₗ[K] M K) (hf : Function.Surjective F) (i j : Option K) :
    (linearPair (splitForm i j)).comp F ≠ 0 := by
  let opp : Option K → Option K := fun z => if z.isSome then none else some 0
  obtain ⟨U,hU⟩ := hf (splitForm (opp i) (opp j))
  intro he
  have hz := LinearMap.congr_fun he U
  rw [LinearMap.comp_apply,linearPair_apply,hU,pair_eval,LinearMap.zero_apply] at hz
  cases i <;> cases j <;>
    simp [opp,splitForm,raw_seg,vector,Raw.eval] at hz

variable [CharP K 2] {l : M K →ₗ[K] K} {a b i j u v : Option K}

theorem ruling_one (hi : l (point a i) = 0) (hj : l (point a j) = 0)
    (hne : i ≠ j) (x : Option K) : l (point a x) = 0 := by
  obtain ⟨c,d,he⟩ := decompose (mt (vector_wed _ _).mp hne) (vector x)
  let f := l.comp (fixedLeft (vector a))
  change f (vector x) = 0
  rw [he,map_add,map_smul,map_smul,show f (vector i) = 0 from hi,
    show f (vector j) = 0 from hj,smul_zero,smul_zero,add_zero]

theorem ruling_two (hi : l (point i b) = 0) (hj : l (point j b) = 0)
    (hne : i ≠ j) (x : Option K) : l (point x b) = 0 := by
  obtain ⟨c,d,he⟩ := decompose (mt (vector_wed _ _).mp hne) (vector x)
  let f := l.comp (fixedRight (vector b))
  change f (vector x) = 0
  rw [he,map_add,map_smul,map_smul,show f (vector i) = 0 from hi,
    show f (vector j) = 0 from hj,smul_zero,smul_zero,add_zero]

theorem union_of_rulings (hn : l ≠ 0)
    (hi : l (point a i) = 0) (hj : l (point a j) = 0)
    (hu : l (point u b) = 0) (hv : l (point v b) = 0)
    (hr : i ≠ j ∨ u ≠ v)
    (hr₁ : i ≠ b ∨ j ≠ b) (hr₂ : u ≠ a ∨ v ≠ a)
    (x y : Option K) : l (point x y) = 0 ↔ a = x ∨ b = y := by
  have cross : l (point a b) = 0 :=
    hr.elim (fun h => ruling_one hi hj h b) (fun h => ruling_two hu hv h a)
  have h₁ : ∀ z, l (point a z) = 0 :=
    hr₁.elim (fun h => ruling_one hi cross h) (fun h => ruling_one hj cross h)
  have h₂ : ∀ z, l (point z b) = 0 :=
    hr₂.elim (fun h => ruling_two hu cross h) (fun h => ruling_two hv cross h)
  constructor
  · intro h
    by_cases hx : a = x
    · exact Or.inl hx
    right
    by_contra hy
    have h₃ := ruling_one (h₂ x) h hy
    exact hn (point_ext fun w z => ruling_two (h₁ z) (h₃ z) hx w)
  · rintro (rfl|rfl)
    · exact h₁ _
    · exact h₂ _

namespace Chart

variable {G : Type*} [AddCommGroup G] {C : Chart G K} {F : M K →ₗ[K] M K} {r : G}

theorem Presents.eval_zero (H : C.Presents r F) (t x y : G) :
    (raw (F (C.j t))).eval (C.h x) (C.h y) = 0 ↔
    C.h (t+r) = C.h x ∨ C.h (t-r) = C.h y := by
  obtain ⟨a,ha,he⟩ := H t
  rw [he,eval_scale,mul_eq_zero,or_iff_right ha,← pair_eval,splitForm,splitForm,
    pair_seg,mul_eq_zero,vector_wed_swap,vector_wed_swap]

end Chart

end BinarySecant.Dual

