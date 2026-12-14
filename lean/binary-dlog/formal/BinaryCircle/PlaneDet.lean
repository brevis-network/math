import BinaryCircle.PlaneNormalize
import BinaryKummer.Realize

/-!
# Determinant planes of two evaluations

The vectors `u,v` are the evaluations of the two chosen basis maps at
the first flag. The second row uses their q-th powers. A rational
combination is never allowed to kill the first flag. This hypothesis
covers both an invertible evaluation and one with nonrational kernel.
-/

namespace BinaryCircle.Plane

variable {q : ℕ} {K F : Type*} [Field K] [Field F]

/-- In characteristic two this linear form annihilates the direction x. -/
def line : Option K → K × K → K
  | none, w => w.2
  | some x, w => w.1 + x*w.2

def wedge (u v : K × K) := u.1*v.2+v.1*u.2

/-- Coefficients from expanding the two-row determinant. -/
def plane (q : ℕ) (u v : K × K) : Raw K :=
  ⟨u.2*v.2^q+v.2*u.2^q,u.2*v.1^q+v.2*u.1^q,
    u.1*v.2^q+v.1*u.2^q,u.1*v.1^q+v.1*u.1^q⟩

/-- Coordinatewise conjugation of an evaluation vector. -/
def bar (q : ℕ) (w : K × K) : K × K := (w.1^q,w.2^q)

theorem line_combine (ι : F →+* K) (u v : K × K) (x : Option K) (a : F) :
    line x (combine ι u v (some a)) = ι a * line x u + line x v := by
  cases x <;> simp only [line,combine]
  ring

variable [CharP K 2]

theorem direction_iff [DecidableEq K] {w : K × K} (hw : w ≠ 0) (x : Option K) :
    direction w = x ↔ line x w = 0 := by
  cases x with
  | none =>
    by_cases h : w.2 = 0 <;> simp [direction,line,h]
  | some x =>
    by_cases h : w.2 = 0
    · have hn : w.1 ≠ 0 := fun he => hw (Prod.ext he h)
      simp [direction,line,h,hn]
    · rw [direction,if_neg h,Option.some.injEq,div_eq_iff h,line,CharTwo.add_eq_zero]

theorem plane_eval (u v : K × K) (x y : Option K) :
    (plane q u v).eval x y =
      line x u * line y (bar q v) - line x v * line y (bar q u) := by
  rw [CharTwo.sub_eq_add]
  cases x <;> cases y <;> simp only [plane,line,bar,Raw.eval] <;> ring

theorem line_frob (hp : ∃ n : ℕ, q = 2^n) (x : Option K) (u : K × K) :
    line (frob q x) (bar q u) = line x u ^ q := by
  cases x <;> simp only [line,bar,frob,Option.map_none,Option.map_some,Plane.add_pow hp,mul_pow]

theorem plane_graph (hp : ∃ n : ℕ, q = 2^n) (u v : K × K) (x : Option K) :
    (plane q u v).eval x (frob q x) = line x u * line x v ^ q - line x v * line x u ^ q := by
  rw [plane_eval,line_frob hp,line_frob hp]

theorem plane_disc (hp : ∃ n : ℕ, q = 2^n) (u v : K × K) :
    (plane q u v).disc = (wedge u v)^(q+1) := by
  rw [Raw.disc,plane,wedge,pow_succ,Plane.add_pow hp,mul_pow,mul_pow]
  simp only [← CharTwo.sub_eq_add]
  ring

theorem plane_star [Fintype K] (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (u v : K × K) : (plane q u v).star q = plane q u v := by
  ext <;> simp only [plane,Raw.star,Plane.add_pow hp,mul_pow,pow_twice hK] <;> ring

theorem plane_compatible [Fintype K] (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) (u v : K × K) : (plane q u v).Compatible q :=
  ⟨1,one_ne_zero,by rw [plane_star hp hK]; ext <;> simp [Raw.scale]⟩

theorem common_det_zero (x : Option K) {u v : K × K}
    (hu : line x u = 0) (hv : line x v = 0) : wedge u v = 0 := by
  cases x with
  | none =>
    change u.2 = 0 at hu
    change v.2 = 0 at hv
    simp [wedge,hu,hv]
  | some x =>
    rw [line,CharTwo.add_eq_zero] at hu hv
    rw [wedge,hu,hv,CharTwo.add_eq_zero]
    ring

variable [Fintype F]

private theorem lift_ratio (hF : Fintype.card F = q) (ι : F →+* K)
    {x y z w : K} (hx : x ≠ 0)
    (h₁ : x*y^q+y*x^q = 0) (h₂ : z*y^q+w*x^q = 0) :
    ∃ a : F, ι a*x+y = 0 ∧ ι a*z+w = 0 := by
  rw [CharTwo.add_eq_zero] at h₁ h₂
  have he : (y/x)^q = y/x := by
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ hx) hx,mul_comm (y^q),h₁]
  obtain ⟨a,ha⟩ := (BinaryKummer.Realize.fixed_iff hF ι _).mp he
  have hax : ι a*x = y := (eq_div_iff hx).mp ha
  have haq : (ι a)^q = ι a := by rw [← map_pow,← hF,FiniteField.pow_card]
  refine ⟨a,CharTwo.add_eq_zero.mpr hax,CharTwo.add_eq_zero.mpr ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero q hx)
  rw [← h₂,← hax,mul_pow,haq]
  ring

/-- Nonvanishing is a consequence of the fact that every rational
projective combination defines a direction. -/
theorem plane_nonzero (hF : Fintype.card F = q) (ι : F →+* K)
    {u v : K × K} (hn : ∀ a, combine ι u v a ≠ 0) :
    (plane q u v).Nonzero := by
  by_contra h
  simp only [Raw.Nonzero,plane,ne_eq,not_or,not_not] at h
  have hu : u ≠ 0 := hn none
  by_cases he : u.1 = 0
  · have hx : u.2 ≠ 0 := fun hv => hu (Prod.ext he hv)
    obtain ⟨a,h₁,h₂⟩ := lift_ratio hF ι hx h.1 h.2.2.1
    exact hn (some a) (Prod.ext h₂ h₁)
  · obtain ⟨a,h₁,h₂⟩ := lift_ratio hF ι he h.2.2.2 h.2.1
    exact hn (some a) (Prod.ext h₁ h₂)

/-- Every rational projective combination gives a root on the
Frobenius graph. -/
theorem graph_zero [DecidableEq K] (hp : ∃ n : ℕ, q = 2^n)
    (hF : Fintype.card F = q) (ι : F →+* K) {u v : K × K}
    (hn : ∀ a, combine ι u v a ≠ 0) {a : Option F} {x : Option K}
    (he : direction (combine ι u v a) = x) : (plane q u v).eval x (frob q x) = 0 := by
  have hl := (direction_iff (hn a) x).mp he
  have hq : q ≠ 0 := by obtain ⟨k,rfl⟩ := hp; exact pow_ne_zero _ (by decide)
  rw [plane_graph hp]
  cases a with
  | none =>
    change line x u = 0 at hl
    rw [hl,zero_pow hq,zero_mul,mul_zero,sub_zero]
  | some a =>
    rw [line_combine,CharTwo.add_eq_zero] at hl
    have haq : (ι a)^q = ι a := by rw [← map_pow,← hF,FiniteField.pow_card]
    rw [← hl,mul_pow,haq]
    ring

end BinaryCircle.Plane
