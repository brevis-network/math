import BinaryCircle.PlaneBasic
import BinaryHecke.Model

/-!
# Homogeneous coordinates on the horizontal projective line

An invertible two-by-two matrix acts on vectors, including the vector
representing infinity. Its determinant controls equality of directions
and the change of determinants of pairs of columns.
-/

namespace BinaryCircle.Plane

variable {K : Type*} [Field K]

def detPair (u v : K × K) : K := u.1*v.2 - u.2*v.1

structure Mobius (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  d : K
  nz : a*d - b*c ≠ 0

theorem direction_eq_iff [DecidableEq K] {v w : K × K} (hv : v ≠ 0) (hw : w ≠ 0) :
    direction v = direction w ↔ detPair v w = 0 := by
  by_cases h : v.2 = 0
  · have h' : v.1 ≠ 0 := fun e => hv (Prod.ext e h)
    by_cases k : w.2 = 0 <;> simp [direction,detPair,h,k,h']
  by_cases k : w.2 = 0
  · have k' : w.1 ≠ 0 := fun e => hw (Prod.ext e k)
    simp [direction,detPair,h,k,k']
  rw [direction,direction,if_neg h,if_neg k,Option.some.injEq,div_eq_div_iff h k,
    detPair,sub_eq_zero,mul_comm w.1]

namespace Mobius

variable (M : Mobius K)

def apply (v : K × K) : K × K := (M.a*v.1 + M.b*v.2, M.c*v.1 + M.d*v.2)

def id (K : Type*) [Field K] : Mobius K := ⟨1,0,0,1,by simp⟩

@[simp] theorem id_apply (v : K × K) : (id K).apply v = v := by simp [id,apply]

@[simp] theorem apply_zero : M.apply 0 = 0 := by simp [apply]

theorem apply_add (u v : K × K) : M.apply (u+v) = M.apply u + M.apply v := by
  ext <;> simp [apply] <;> ring

theorem apply_smul (r : K) (v : K × K) : M.apply (r • v) = r • M.apply v := by
  ext <;> simp [apply] <;> ring

theorem det_apply (u v : K × K) :
    detPair (M.apply u) (M.apply v) = (M.a*M.d-M.b*M.c) * detPair u v := by
  unfold detPair apply
  ring

theorem apply_ne_zero {v : K × K} (hv : v ≠ 0) : M.apply v ≠ 0 := by
  intro he
  apply hv
  have h (w : K × K) : detPair v w = 0 := by
    apply (mul_eq_zero.mp (show (M.a*M.d-M.b*M.c) * detPair v w = 0 by
      rw [← M.det_apply,he]
      simp [detPair])).resolve_left M.nz
  exact Prod.ext (by simpa [detPair] using h (0,1)) (by simpa [detPair] using h (1,0))

theorem direction_eq_iff [DecidableEq K] {u v : K × K} (hu : u ≠ 0) (hv : v ≠ 0) :
    direction (M.apply u) = direction (M.apply v) ↔ direction u = direction v := by
  rw [Plane.direction_eq_iff (M.apply_ne_zero hu) (M.apply_ne_zero hv),
    Plane.direction_eq_iff hu hv,M.det_apply,mul_eq_zero,or_iff_right M.nz]

end Mobius

open BinaryHecke.Model

variable {k : Type*} [Field k] [Algebra k K] {A C : k}

/-- Projective horizontal coordinate of a geometric point. -/
def abscissa : Point K A C → K × K
  | .zero => (1,0)
  | .some z _ _ => (z,1)

@[simp] theorem abscissa_zero : abscissa (0 : Point K A C) = (1,0) := rfl

theorem abscissa_of_ne_zero {P : Point K A C} (hp : P ≠ 0) :
    abscissa P = (x P,1) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ => rfl

theorem abscissa_ne_zero (P : Point K A C) : abscissa P ≠ 0 := by
  cases P <;> simp [abscissa]

@[simp] theorem abscissa_neg (P : Point K A C) : abscissa (-P) = abscissa P := by
  cases P <;> rfl

theorem abscissa_eq_iff [DecidableEq K] (P Q : Point K A C) :
    direction (abscissa P) = direction (abscissa Q) ↔ P = Q ∨ P = -Q := by
  constructor
  · intro h
    by_cases hp : P = 0
    · by_cases hq : Q = 0
      · exact .inl (hp.trans hq.symm)
      · simp [hp,abscissa_of_ne_zero hq,direction] at h
    by_cases hq : Q = 0
    · simp [hq,abscissa_of_ne_zero hp,direction] at h
    apply pair _ _ hp hq
    simpa [abscissa_of_ne_zero hp,abscissa_of_ne_zero hq,direction] using h
  · rintro (rfl|rfl)
    · rfl
    · rw [abscissa_neg]

end BinaryCircle.Plane
