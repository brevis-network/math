import BinarySecant.Polar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Linear algebra of the split quadric

We work in the four-dimensional space of matrices over a binary field.
A lift of a quadric point is an outer product. Three points with both
sets of coordinates pairwise distinct are independent. A linear form
vanishing on them and nonzero at a fourth point detects a basis.
-/

namespace BinarySecant.Dual

open BinaryCircle.Plane

variable {K : Type*} [Field K]

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V (K : Type*) := K × K

/-- The common bilinear-form coordinates. -/
def raw (A : M K) : Raw K := ⟨A 0 0,A 0 1,A 1 0,A 1 1⟩

def qform (A : M K) := singular (raw A)

def pair (A B : M K) := polar (raw A) (raw B)

def vector : Option K → V K
  | none => (1,0)
  | some a => (a,1)

def wed (u v : V K) := u.1*v.2+u.2*v.1

def seg (u v : V K) : M K :=
  !![u.1*v.1,u.1*v.2;u.2*v.1,u.2*v.2]

theorem raw_seg (u v : V K) : raw (seg u v) =
    ⟨u.1*v.1,u.1*v.2,u.2*v.1,u.2*v.2⟩ := rfl

theorem raw_smul (a : K) (A : M K) : raw (a • A) = (raw A).scale a := by
  simp only [raw,Raw.scale,Matrix.smul_apply,smul_eq_mul]

theorem pair_comm (A B : M K) : pair A B = pair B A := by
  unfold pair polar
  ring

def linearPair (B : M K) : M K →ₗ[K] K where
  toFun A := pair A B
  map_add' A C := by simp only [pair,raw,polar,Matrix.add_apply]; ring
  map_smul' a A := by
    simp only [pair,raw,polar,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

@[simp] theorem linearPair_apply (A B : M K) : linearPair B A = pair A B := rfl

theorem pair_scale (a b : K) (A B : M K) :
    pair (a • A) (b • B) = a*b*pair A B := by
  simp only [pair,raw_smul,Raw.scale,polar]
  ring

theorem qform_smul (a : K) (A : M K) : qform (a • A) = a^2*qform A := by
  simp only [qform,raw_smul,Raw.scale,singular]
  ring

theorem qform_comb (a b : K) (A B : M K) :
    qform (a • A + b • B) = a^2*qform A + b^2*qform B + a*b*pair A B := by
  simp only [qform,raw,singular,pair,polar,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_seg (u v w z : V K) :
    pair (seg u v) (seg w z) = wed u w * wed v z := by
  simp only [pair,raw_seg,polar,wed]
  ring

def fixedLeft (u : V K) : V K →ₗ[K] M K where
  toFun := seg u
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [seg,mul_add]
  map_smul' a v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [seg,mul_left_comm]

def fixedRight (v : V K) : V K →ₗ[K] M K where
  toFun u := seg u v
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [seg,add_mul]
  map_smul' a v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [seg,mul_assoc]

@[simp] theorem fixedLeft_apply (u v : V K) : fixedLeft u v = seg u v := rfl

@[simp] theorem fixedRight_apply (u v : V K) : fixedRight v u = seg u v := rfl

variable [CharP K 2]

@[simp] theorem wed_self (x : V K) : wed x x = 0 := by
  rw [wed,CharTwo.add_eq_zero,mul_comm]

omit [CharP K 2] in
theorem wed_comm (x y : V K) : wed x y = wed y x := by
  unfold wed
  ring

theorem vector_wed (x y : Option K) :
    wed (vector x) (vector y) = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [wed,vector,CharTwo.add_eq_zero]

theorem vector_wed_swap (x y : Option K) :
    wed (vector x).swap (vector y).swap = 0 ↔ x = y := by
  rw [← vector_wed,show wed (vector x).swap (vector y).swap =
      wed (vector x) (vector y) by simp [wed,add_comm]]

@[simp] theorem qform_seg (u v : V K) : qform (seg u v) = 0 := by
  simp only [qform,singular,raw_seg,CharTwo.add_eq_zero]
  ring

@[simp] theorem pair_self (A : M K) : pair A A = 0 := by
  rw [pair,polar,add_assoc (_+_),CharTwo.add_eq_zero]
  rw [mul_comm (raw A).f,mul_comm (raw A).u]
  rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]

private theorem vanish_two {x y : M K} {a b : K} (hxy : pair x y ≠ 0)
    (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have ha := congrArg (linearPair y) h
  have hb := congrArg (linearPair x) h
  simp only [map_add,map_smul,linearPair_apply,pair_self,map_zero,smul_eq_mul,
    mul_zero,add_zero,zero_add] at ha hb
  exact ⟨(mul_eq_zero.mp ha).resolve_right hxy,
    (mul_eq_zero.mp hb).resolve_right (by rwa [pair_comm])⟩

theorem vanish_three {x y z : M K} {a b c : K}
    (hx : qform x = 0) (hy : qform y = 0) (hz : qform z = 0)
    (hxy : pair x y ≠ 0) (hyz : pair y z ≠ 0) (hxz : pair x z ≠ 0)
    (h : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he := congrArg qform (add_eq_zero_iff_eq_neg.mp h)
  rw [qform_comb,hx,hy,mul_zero,mul_zero,zero_add,zero_add,← neg_smul,
    qform_smul,hz,mul_zero] at he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hxy) with ha|hb
  · rw [ha,zero_smul,zero_add] at h
    exact ⟨ha,vanish_two hyz h⟩
  · rw [hb,zero_smul,add_zero] at h
    obtain ⟨ha,hc⟩ := vanish_two hxz h
    exact ⟨ha,hb,hc⟩

/-- A three-point slice of the quadric and an off-plane fourth point. -/
theorem frame {x y z w : M K} (l : M K →ₗ[K] K)
    (hx : qform x = 0) (hy : qform y = 0) (hz : qform z = 0)
    (hxy : pair x y ≠ 0) (hyz : pair y z ≠ 0) (hxz : pair x z ≠ 0)
    (h₁ : l x = 0) (h₂ : l y = 0) (h₃ : l z = 0) (h₄ : l w ≠ 0) :
    LinearIndependent K ![x,y,z,w] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_four] at ha
  change a 0 • x + a 1 • y + a 2 • z + a 3 • w = 0 at ha
  have e := congrArg l ha
  simp only [map_add,map_smul,smul_eq_mul,h₁,h₂,h₃,mul_zero,zero_add,map_zero] at e
  have h₃' := (mul_eq_zero.mp e).resolve_right h₄
  rw [h₃',zero_smul,add_zero] at ha
  obtain ⟨h₀',h₁',h₂'⟩ := vanish_three hx hy hz hxy hyz hxz ha
  intro i
  fin_cases i
  · exact h₀'
  · exact h₁'
  · exact h₂'
  · exact h₃'

omit [CharP K 2] in
theorem extend_frame {x y z w : M K} (h : LinearIndependent K ![x,y,z,w])
    {f g : M K →ₗ[K] K} (hx : f x = g x) (hy : f y = g y) (hz : f z = g z)
    (hw : f w = g w) (a : M K) : f a = g a := by
  let b := basisOfLinearIndependentOfCardEqFinrank h
    (by simp [M,Module.finrank_matrix])
  have hf : f = g := by
    apply b.ext
    intro i
    rw [show b i = ![x,y,z,w] i by simp [b]]
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hw
  rw [hf]



/-- A projective label for the split quadric. -/
def point (x y : Option K) := seg (vector x) (vector y)

/-- The rank-one plane vanishing on the union of two rulings. -/
def splitForm (x y : Option K) := seg (vector x).swap (vector y).swap

/-- The three degree-two pencils, specified only by the equivalence
relations on their geometric fibres. -/
structure Chart (G K : Type*) [AddCommGroup G] [Field K] where
  b : G
  A : G
  u : G → Option K
  v : G → Option K
  h : G → Option K
  plus : ∀ t w, u t = u w ↔ t = w ∨ t+w = b+A
  minus : ∀ t w, v t = v w ↔ t = w ∨ t+w = b-A
  middle : ∀ t w, h t = h w ↔ t = w ∨ t+w = b

namespace Chart

variable {G : Type*} [AddCommGroup G] (C : Chart G K)

def j (t : G) := point (C.u t) (C.v t)

/-- On the embedded curve the translated evaluation is given by a pair
of rank-one directions, up to choice of projective lifts. -/
def Presents (r : G) (F : M K →ₗ[K] M K) : Prop :=
  ∀ t, ∃ a : K, a ≠ 0 ∧ F (C.j t) = a • splitForm (C.h (t+r)) (C.h (t-r))

end Chart

end BinarySecant.Dual

