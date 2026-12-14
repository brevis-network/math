import BinarySecant.DualFrames

/-!
# Elementary interpolation on the two rulings

Two distinct zeros of a homogeneous quadratic on a projective line
determine it up to scale, and three distinct values determine it
without any scaling. All identities are stated on vector lifts.
-/

namespace BinarySecant.Dual

variable {K : Type*} [Field K] [CharP K 2]

theorem expand (u v w : V K) :
    wed u v • w = wed w v • u + wed u w • v := by
  have hd (x y : V K) : wed x y = x.1*y.2 - x.2*y.1 := (CharTwo.sub_eq_add _ _).symm
  apply Prod.ext
  · change wed u v * w.1 = wed w v * u.1 + wed u w * v.1
    simp only [hd]
    ring
  · change wed u v * w.2 = wed w v * u.2 + wed u w * v.2
    simp only [hd]
    ring

theorem decompose {u v : V K} (h : wed u v ≠ 0) (w : V K) :
    ∃ a b : K, w = a • u + b • v := by
  refine ⟨(wed u v)⁻¹ * wed w v, (wed u v)⁻¹ * wed u w, ?_⟩
  rw [mul_smul,mul_smul,← smul_add,← expand,inv_smul_smul₀ h]

omit [CharP K 2] in
theorem wed_smul (u v : V K) (a : K) : wed (a • u) v = a * wed u v := by
  change a*u.1*v.2+a*u.2*v.1 = a*(u.1*v.2+u.2*v.1)
  ring

theorem decompose_ne {u v : V K} (h : wed u v ≠ 0)
    {w : V K} (hu : wed w u ≠ 0) (hv : wed w v ≠ 0) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ w = a • u + b • v := by
  obtain ⟨a,b,e⟩ := decompose h w
  refine ⟨a,b,?_,?_,e⟩
  · intro ha
    rw [e,ha,zero_smul,zero_add,wed_smul,wed_self,mul_zero] at hv
    exact hv rfl
  · intro hb
    rw [e,hb,zero_smul,add_zero,wed_smul,wed_self,mul_zero] at hu
    exact hu rfl

omit [CharP K 2] in
theorem qform_apply (F : V K →ₗ[K] M K) (x y : V K) (a b : K) :
    qform (F (a • x + b • y)) =
    a^2*qform (F x) + b^2*qform (F y) + a*b*pair (F x) (F y) := by
  rw [map_add,map_smul,map_smul,qform_comb]

variable {F J : V K →ₗ[K] M K} {x y z : V K}

/-- A common pair of zeros on a ruling fixes the relative scale.
The last assertion also rules out any third zero. -/
theorem two_roots (hxy : wed x y ≠ 0)
    (hx : qform (F x) = 0) (hy : qform (F y) = 0)
    (hx' : qform (J x) = 0) (hy' : qform (J y) = 0)
    (hn : pair (J x) (J y) ≠ 0) :
    ∃ c : K, (∀ w, qform (F w) = c * qform (J w)) ∧
      ∀ w, wed w x ≠ 0 → wed w y ≠ 0 → qform (J w) ≠ 0 := by
  refine ⟨pair (F x) (F y) / pair (J x) (J y),?_,?_⟩
  · intro w
    obtain ⟨a,b,rfl⟩ := decompose hxy w
    rw [qform_apply,qform_apply,hx,hy,hx',hy']
    field_simp
    ring
  · intro w hw₁ hw₂
    obtain ⟨a,b,ha,hb,rfl⟩ := decompose_ne hxy hw₁ hw₂
    rw [qform_apply,hx',hy',mul_zero,mul_zero,zero_add,zero_add]
    exact mul_ne_zero (mul_ne_zero ha hb) hn

theorem three_values {c : K} (hxy : wed x y ≠ 0)
    (hzx : wed z x ≠ 0) (hzy : wed z y ≠ 0)
    (hx : qform (F x) = c * qform (J x))
    (hy : qform (F y) = c * qform (J y))
    (hz : qform (F z) = c * qform (J z))
    (w : V K) : qform (F w) = c * qform (J w) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := decompose_ne hxy hzx hzy
  rw [qform_apply,qform_apply,hx,hy] at hz
  have hp : pair (F x) (F y) = c * pair (J x) (J y) := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    apply add_left_cancel (a := a^2*(c*qform (J x))+b^2*(c*qform (J y)))
    rw [hz]
    ring
  obtain ⟨u,v,rfl⟩ := decompose hxy w
  rw [qform_apply,qform_apply,hx,hy,hp]
  ring

def transpose : M K →ₗ[K] M K where
  toFun A := A.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharP K 2] in
@[simp] theorem transpose_seg (x y : V K) : transpose (seg x y) = seg y x := by
  ext i j
  change seg x y j i = seg y x i j
  fin_cases i <;> fin_cases j <;> simp [seg,mul_comm]

end BinarySecant.Dual

