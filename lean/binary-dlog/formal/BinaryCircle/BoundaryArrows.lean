import BinaryCircle.BoundaryData
import BinaryCircle.PlaneAdjugate

/-!
# The projective kernel test from the adjugate and evaluation arrows

Both geometric maps are expressed over the rational field in bases
of dimension two. Their evaluations at the marked fiber have entries
in the quadratic field. A semilinear evaluation map and the two
adjugate columns give the composite vanishing test for all parameters.
-/

noncomputable section

namespace BinaryCircle.Boundary

open Matrix PlaneSection

variable {k K : Type*} [Field k] [Field K]

def coords (v : V K) : K × K := (v 0,v 1)

private theorem coords_ne {v : V K} (hv : v≠0) : coords v ≠ 0 := by
  intro he
  apply hv
  funext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

private theorem line_smul (x : Option K) (t : K) (v : V K) :
    Plane.line x (coords (t • v)) = t * Plane.line x (coords v) := by
  cases x <;> simp only [coords,Plane.line,Pi.smul_apply,smul_eq_mul]
  ring

private theorem wedge_line [CharP K 2] [DecidableEq K] {v : V K} (hv : v≠0)
    {x : Option K} (hx : Plane.direction (coords v)=x) (w : V K) :
    wedge v w = 0 ↔ Plane.line x (coords w) = 0 := by
  have hline := (Plane.direction_iff (coords_ne hv) x).mp hx
  constructor
  · intro he
    obtain ⟨t,rfl⟩ := (wedge_zero hv _).mp he
    rw [line_smul,hline,mul_zero]
  · intro he
    have hd := Plane.common_det_zero x hline he
    rw [wedge,CharTwo.sub_eq_add,mul_comm (v 1)]
    exact hd

/-- Evaluation of the two basis maps at the marked point. -/
structure Frame (ι : k →+* K) (v w : K × K) where
  first : M K
  second : M K
  flag : V K
  flag_ne : flag ≠ 0
  left : coords (first *ᵥ flag) = v
  right : coords (second *ᵥ flag) = w

variable {ι : k →+* K} {v w : K × K} (B : Frame ι v w)

namespace Frame

def matrix (y : k × k) : M K := (ι y.1) • B.first + (ι y.2) • B.second

theorem combine (b : Option k) :
    coords (B.matrix (vec b) *ᵥ B.flag) = Plane.combine ι v w b := by
  cases b with
  | none => simp [matrix,vec,Rank.vec,Plane.combine,B.left]
  | some b =>
    have he : coords (B.matrix (vec (some b)) *ᵥ B.flag) =
        Plane.combine ι (coords (B.first *ᵥ B.flag)) (coords (B.second *ᵥ B.flag)) (some b) := by
      simp [matrix,vec,Rank.vec,Plane.combine,coords,add_mulVec,smul_mulVec]
    rwa [B.left,B.right] at he

/-- Full-rank evaluations cannot annihilate the marked flag.
Nonvanishing need only be checked on the singular parameters. -/
theorem nonvanishing (nonsingular : ∀ b, (B.matrix (vec b)).det = 0 →
    B.matrix (vec b) *ᵥ B.flag ≠ 0) (b : Option k) :
    Plane.combine ι v w b ≠ 0 := by
  rw [← B.combine]
  apply coords_ne
  intro h
  have he := congrArg (fun y => (B.matrix (vec b)).adjugate *ᵥ y) h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at he
  exact nonsingular b ((smul_eq_zero.mp he).resolve_right B.flag_ne) h

variable [DecidableEq K]

/-- A rational subline and its two evaluation arrows. -/
structure Arrows (x : Option K) (F G : k × k →ₗ[k] k × k) where
  line : V K
  line_ne : line ≠ 0
  label : Plane.direction (coords line) = x
  ev : k × k →ₛₗ[ι] V K
  column₀ : ev (F (1,0)) = B.first.adjugate *ᵥ line
  column₁ : ev (F (0,1)) = B.second.adjugate *ᵥ line
  quotient : ∀ y, G y = 0 ↔ wedge (ev y) B.flag=0

namespace Arrows

variable {B} {x : Option K} {F G : k × k →ₗ[k] k × k} (A : B.Arrows x F G)

theorem eval (y : k × k) : A.ev (F y) = (B.matrix y).adjugate *ᵥ A.line := by
  have he : F y = y.1 • F (1,0) + y.2 • F (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [he,map_add,LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ,A.column₀,A.column₁,
    matrix,adjugate_linear,add_mulVec,smul_mulVec,smul_mulVec]

include A in
theorem test [CharP K 2] (b : Option k) :
    G (F (vec b)) = 0 ↔ Plane.line x (Plane.combine ι v w b) = 0 := by
  rw [A.quotient,A.eval,← wedge_adjugate,wedge_line A.line_ne A.label,B.combine]

end Arrows
end Frame
end BinaryCircle.Boundary
