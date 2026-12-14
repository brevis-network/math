import BinarySecant.Dual

/-!
# Three corners of a pair of rulings

In the translated grid coordinates two points share their first direction.
A third point can always be chosen off that ruling. These three lifts are
independent even if two of the original points shared a ruling. Three common
zeros of this kind determine a nonzero plane up to scale.
-/

namespace BinarySecant.PlaneRow

open BinaryCircle.Plane BinarySecant.Dual

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
private theorem other (x : Option K) : ∃ y, x ≠ y := by
  cases x with
  | none => exact ⟨some 0, by simp⟩
  | some _ => exact ⟨none, by simp⟩

/-- The vanishing of the polar pairing of rank-one forms detects a common
ruling in one of the two projective coordinates. -/
theorem split_pair (i j k l : Option K) :
    pair (splitForm i j) (splitForm k l) = 0 ↔ i = k ∨ j = l := by
  rw [splitForm,splitForm,pair_seg,mul_eq_zero,vector_wed_swap,vector_wed_swap]

omit [CharP K 2] in
private theorem isolate {X Y Z : M K} {a b c : K}
    (h : a • X + b • Y + c • Z = 0) {W : M K}
    (hx : pair X W = 0) (hy : pair Y W = 0) (hz : pair Z W ≠ 0) : c = 0 := by
  have he := congrArg (linearPair W) h
  simp only [map_add,map_smul,linearPair_apply,smul_eq_mul,hx,hy,mul_zero,
    zero_add,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hz

/-- The first two lifts are on one ruling. The third is off that ruling. -/
theorem independent {i j a b c : Option K} (hij : i ≠ j) (hab : a ≠ b)
    {x y z : K}
    (h : x • splitForm i a + y • splitForm i b + z • splitForm j c = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨c',hc⟩ := other c
  have hz : z = 0 := isolate h (W:=splitForm i c')
    ((split_pair _ _ _ _).mpr (Or.inl rfl))
    ((split_pair _ _ _ _).mpr (Or.inl rfl))
    (mt (split_pair _ _ _ _).mp (not_or.mpr ⟨hij.symm,hc⟩))
  rw [hz,zero_smul,add_zero] at h
  have h' (u : Option K) :
      x * pair (splitForm i a) (splitForm j u) +
      y * pair (splitForm i b) (splitForm j u) = 0 := by
    simpa only [map_add,map_smul,linearPair_apply,smul_eq_mul,map_zero] using
      congrArg (linearPair (splitForm j u)) h
  have hx := h' b
  have hy := h' a
  rw [(split_pair i b j b).mpr (Or.inr rfl),mul_zero,add_zero] at hx
  rw [(split_pair i a j a).mpr (Or.inr rfl),mul_zero,zero_add] at hy
  exact ⟨(mul_eq_zero.mp hx).resolve_right
      (mt (split_pair _ _ _ _).mp (not_or.mpr ⟨hij,hab⟩)),
    (mul_eq_zero.mp hy).resolve_right
      (mt (split_pair _ _ _ _).mp (not_or.mpr ⟨hij,hab.symm⟩)),hz⟩

theorem frame {i j a b c : Option K} (hij : i ≠ j) (hab : a ≠ b)
    {X Y Z W : M K} {F : M K →ₗ[K] M K}
    (hx : ∃ t : K, t ≠ 0 ∧ F X = t • splitForm i a)
    (hy : ∃ t : K, t ≠ 0 ∧ F Y = t • splitForm i b)
    (hz : ∃ t : K, t ≠ 0 ∧ F Z = t • splitForm j c)
    {l : M K →ₗ[K] K}
    (h₁ : l X = 0) (h₂ : l Y = 0) (h₃ : l Z = 0) (h₄ : l W ≠ 0) :
    LinearIndependent K ![X,Y,Z,W] := by
  obtain ⟨α,hα,eα⟩ := hx
  obtain ⟨β,hβ,eβ⟩ := hy
  obtain ⟨γ,hγ,eγ⟩ := hz
  rw [Fintype.linearIndependent_iff]
  intro m hm
  rw [Fin.sum_univ_four] at hm
  change m 0 • X + m 1 • Y + m 2 • Z + m 3 • W = 0 at hm
  have h := congrArg l hm
  simp only [map_add,map_smul,smul_eq_mul,h₁,h₂,h₃,mul_zero,zero_add,map_zero] at h
  have hw := (mul_eq_zero.mp h).resolve_right h₄
  rw [hw,zero_smul,add_zero] at hm
  have e := congrArg F hm
  simp only [map_add,map_smul,map_zero,eα,eβ,eγ,smul_smul] at e
  obtain ⟨h₀',h₁',h₂'⟩ := independent hij hab e
  intro n
  fin_cases n
  · exact (mul_eq_zero.mp h₀').resolve_right hα
  · exact (mul_eq_zero.mp h₁').resolve_right hβ
  · exact (mul_eq_zero.mp h₂').resolve_right hγ
  · exact hw

/-- Nonzero linear forms whose kernels contain the three indicated lifts
have exactly the same vanishing locus. -/
theorem vanish_iff {i j a b c : Option K} (hij : i ≠ j) (hab : a ≠ b)
    {X Y Z : M K} {F : M K →ₗ[K] M K}
    (hx : ∃ t : K, t ≠ 0 ∧ F X = t • splitForm i a)
    (hy : ∃ t : K, t ≠ 0 ∧ F Y = t • splitForm i b)
    (hz : ∃ t : K, t ≠ 0 ∧ F Z = t • splitForm j c)
    {f g : M K →ₗ[K] K} (hf : ∃ w, f w ≠ 0) (hg : ∃ w, g w ≠ 0)
    (fx : f X = 0) (fy : f Y = 0) (fz : f Z = 0)
    (gx : g X = 0) (gy : g Y = 0) (gz : g Z = 0)
    (w : M K) : f w = 0 ↔ g w = 0 := by
  constructor
  · intro he
    by_contra h
    obtain ⟨u,hu⟩ := hf
    exact hu (extend_frame (frame hij hab hx hy hz gx gy gz h) (f:=f) (g:=0) fx fy fz he u)
  · intro he
    by_contra h
    obtain ⟨u,hu⟩ := hg
    exact hu (extend_frame (frame hij hab hx hy hz fx fy fz h) (f:=g) (g:=0) gx gy gz he u)

end BinarySecant.PlaneRow

