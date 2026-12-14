import BinarySecant.Polar
import BinarySecant.MatchQuadratic

/-!
# Bilinear incidence arrays in two projective coordinates

For an invertible coefficient form the corresponding grid is a
permutation matrix. The common rows of two such grids are the roots
of a single projective quadratic whose middle coefficient is the
mixed polarization. We also characterize when this quadratic vanishes
identically, over arbitrary characteristic-two fields.
-/

namespace BinarySecant.Match

open BinaryCircle.Plane

variable {K : Type*} [Field K] [CharP K 2]

/-- Evaluate the first argument of a bilinear form, leaving a row vector. -/
def head (F : Raw K) : Option K → K
  | none => F.e
  | some x => F.e*x+F.u

def tail (F : Raw K) : Option K → K
  | none => F.t
  | some x => F.t*x+F.f

omit [CharP K 2] in
theorem eval_none (F : Raw K) (x : Option K) : F.eval x none = head F x := by
  cases x <;> rfl

omit [CharP K 2] in
theorem eval_some (F : Raw K) (x : Option K) (y : K) :
    F.eval x (some y) = head F x * y + tail F x := by
  cases x <;> simp only [Raw.eval,head,tail]
  ring

theorem tail_ne {F : Raw K} (hF : singular F ≠ 0) {x : Option K}
    (hx : head F x = 0) : tail F x ≠ 0 := by
  intro he
  apply hF
  cases x with
  | none => simp only [head,tail] at hx he; simp [singular,hx,he]
  | some x =>
    rw [head,CharTwo.add_eq_zero] at hx
    rw [tail,CharTwo.add_eq_zero] at he
    rw [singular,← hx,← he,CharTwo.add_eq_zero]
    ring

/-- Swap the two arguments. -/
def flip (F : Raw K) : Raw K := ⟨F.e,F.u,F.t,F.f⟩

omit [CharP K 2] in
theorem eval_flip (F : Raw K) (x y : Option K) :
    (flip F).eval x y = F.eval y x := by
  cases x <;> cases y <;> simp only [flip,Raw.eval]
  ring

omit [CharP K 2] in
theorem singular_flip (F : Raw K) : singular (flip F) = singular F := by
  simp [flip,singular,mul_comm]

def lead (F G : Raw K) := F.e*G.t + F.t*G.e
def last (F G : Raw K) := F.u*G.f + F.f*G.u
def shift (F G : Raw K) := F.e*G.f + F.t*G.u

omit [CharP K 2] in
theorem det_eq (F G : Raw K) (x : Option K) :
    head F x * tail G x + tail F x * head G x =
      quad (lead F G) (polar F G) (last F G) x := by
  cases x <;> simp only [head,tail,lead,polar,last,quad]
  ring

/-- The Artin–Schreier parameter differs from the usual quadratic
parameter by a value of the map z ↦ z²+z. -/
theorem determinant (F G : Raw K) :
    lead F G * last F G + shift F G * (polar F G + shift F G) =
    singular F * singular G := by
  unfold lead last shift polar singular
  grind

/-- A common projective zero produces a root in the first coordinate. -/
theorem common {F G : Raw K} {x y : Option K}
    (hf : F.eval x y = 0) (hg : G.eval x y = 0) :
    quad (lead F G) (polar F G) (last F G) x = 0 := by
  rw [← det_eq]
  cases y with
  | none =>
    rw [eval_none] at hf hg
    simp [hf,hg]
  | some y =>
    rw [eval_some,CharTwo.add_eq_zero] at hf hg
    rw [← hf,← hg,CharTwo.add_eq_zero]
    ring

theorem singular_of_similar {F G : Raw K} (h : similar F G) :
    lead F G = 0 ∧ polar F G = 0 ∧ last F G = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  simp only [lead,polar,last,Raw.scale]
  grind

theorem similar_of_singular {F G : Raw K} (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    (ha : lead F G = 0) (hb : polar F G = 0) (hc : last F G = 0) :
    similar F G := by
  have ht : shift F G ≠ 0 := by
    intro h
    have hh := determinant F G
    rw [ha,h,zero_mul,zero_mul,zero_add] at hh
    exact mul_ne_zero hF hG hh.symm
  refine ⟨shift F G / singular G, div_ne_zero ht hG, ?_⟩
  have he : shift F G = F.u*G.t + F.f*G.e := by
    rw [← CharTwo.add_eq_zero,shift]
    convert hb using 1
    unfold polar
    ring
  have hh₁ : F.e * singular G = shift F G * G.e + lead F G * G.u := by
    unfold singular shift lead
    grind
  have hh₂ : F.t * singular G = shift F G * G.t + lead F G * G.f := by
    unfold singular shift lead
    grind
  have hh₃ : F.u * singular G = shift F G * G.u + last F G * G.e := by
    rw [he]
    unfold singular last
    grind
  have hh₄ : F.f * singular G = shift F G * G.f + last F G * G.t := by
    rw [he]
    unfold singular last
    grind
  simp only [ha,hc,zero_mul,add_zero] at hh₁ hh₂ hh₃ hh₄
  ext <;> simp only [Raw.scale,div_mul_eq_mul_div,eq_div_iff hG]
  · exact hh₁
  · exact hh₂
  · exact hh₃
  · exact hh₄

variable [DecidableEq K]

/-- The second coordinate on the graph, including infinity. -/
def value (F : Raw K) (x : Option K) : Option K :=
  if head F x = 0 then none else some (tail F x / head F x)

theorem graph {F : Raw K} (hF : singular F ≠ 0) (x y : Option K) :
    F.eval x y = 0 ↔ y = value F x := by
  cases y with
  | none =>
    rw [eval_none]
    by_cases h : head F x = 0 <;> simp [h,value]
  | some y =>
    rw [eval_some]
    by_cases h : head F x = 0
    · simp [h,value,tail_ne hF h]
    rw [value, if_neg h,Option.some.injEq,CharTwo.add_eq_zero,eq_div_iff h,mul_comm]

theorem graph_flip {F : Raw K} (hF : singular F ≠ 0) (x y : Option K) :
    F.eval x y = 0 ↔ x = value (flip F) y := by
  rw [← eval_flip, graph ((singular_flip F).trans_ne hF)]

/-- The grid defined by an invertible form is a permutation. -/
def perm (F : Raw K) (hF : singular F ≠ 0) : Equiv.Perm (Option K) where
  toFun := value F
  invFun := value (flip F)
  left_inv x := ((graph_flip hF x _).mp ((graph hF x _).mpr rfl)).symm
  right_inv y := ((graph hF _ y).mp ((graph_flip hF _ y).mpr rfl)).symm

theorem second {F : Raw K} (hF : singular F ≠ 0) (G : Raw K) (x : Option K) :
    G.eval x (value F x) = 0 ↔ quad (lead F G) (polar F G) (last F G) x = 0 := by
  refine ⟨common ((graph hF x _).mpr rfl), ?_⟩
  rw [← det_eq, value]
  split
  next h =>
    rw [eval_none,h,zero_mul,zero_add,mul_eq_zero,or_iff_right (tail_ne hF h)]
    exact id
  next h =>
    rw [eval_some,CharTwo.add_eq_zero,CharTwo.add_eq_zero,
      ← mul_div_assoc, div_eq_iff h, mul_comm (head G x),mul_comm (tail G x)]
    exact Eq.symm

end BinarySecant.Match

