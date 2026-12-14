import BinaryCircle.PlaneEvaluation
import Mathlib.Algebra.DualNumber

/-!
# First-order lifts for a nonsplit self-extension

Work in a common function field, with regular functions on the charts
and overlaps of a cover. The only cohomological input is that the
first Čech cohomology of the structure sheaf has dimension one.

If a represents a nonsplit extension, every infinitesimal line
deformation c is of the form βa + db. Explicit rows and columns over
the dual numbers lift the quotient and subline at the same time.
-/

noncomputable section

namespace BinaryCircle.PlaneSection.Cech

open Matrix

variable {K E I : Type*} [Field K] [Field E] [Algebra K E]

/-- Regular functions on charts and pairwise overlaps, viewed in the
function field of an integral curve. -/
structure Cover (K E I : Type*) [Field K] [Field E] [Algebra K E] where
  chart : I → Subalgebra K E
  overlap : I → I → Subalgebra K E
  left : ∀ i j, chart i ≤ overlap i j
  right : ∀ i j, chart j ≤ overlap i j

namespace Cover

variable (S : Cover K E I)

/-- Additive Čech cocycles for the structure sheaf. -/
def cocycles : Submodule K (I → I → E) where
  carrier := {a | (∀ i j, a i j ∈ S.overlap i j) ∧
                   ∀ i j k, a i j + a j k = a i k}
  zero_mem' := ⟨fun i j => (S.overlap i j).zero_mem, by simp⟩
  add_mem' := by
    rintro a c ⟨ha,ha'⟩ ⟨hc,hc'⟩
    exact ⟨fun i j => (S.overlap i j).add_mem (ha i j) (hc i j),
      fun i j k => by simp only [Pi.add_apply]; rw [add_add_add_comm,ha',hc']⟩
  smul_mem' := by
    rintro r a ⟨ha,ha'⟩
    exact ⟨fun i j => (S.overlap i j).smul_mem (ha i j) r,
      fun i j k => by simp only [Pi.smul_apply]; rw [← smul_add,ha']⟩

/-- A change of regular local splittings. -/
def coboundary : (∀ i, S.chart i) →ₗ[K] S.cocycles where
  toFun b := ⟨fun i j => (b i : E) - b j,
    ⟨fun i j => (S.overlap i j).sub_mem (S.left i j (b i).property)
      (S.right i j (b j).property),fun i j k => sub_add_sub_cancel _ _ _⟩⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext i j
    change ((a i : E) + b i) - (a j + b j : E) = _ - _ + (_ - _)
    abel
  map_smul' := by
    intro r b
    apply Subtype.ext
    funext i j
    exact (smul_sub r (b i : E) (b j : E)).symm

/-- The quotient by changes of splitting. -/
abbrev HOne := S.cocycles ⧸ LinearMap.range S.coboundary

variable {S}

/-- A nonsplit class spans the tangent space. The correction term is
regular on every chart, not just at the generic point. -/
theorem decompose (hg : Module.finrank K S.HOne = 1)
    {a : S.cocycles} (ha : a ∉ LinearMap.range S.coboundary) (c : S.cocycles) :
    ∃ (β : K) (b : ∀ i, S.chart i), ∀ i j,
      c.val i j = algebraMap K E β * a.val i j + ((b i : E) - b j) := by
  let V := LinearMap.range S.coboundary
  have hn : V.mkQ a ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    exact ha
  obtain ⟨β,hβ⟩ := (finrank_eq_one_iff_of_nonzero' _ hn).mp hg (V.mkQ c)
  have h : c - β • a ∈ V := by
    apply (Submodule.Quotient.eq V).mp
    change V.mkQ c = V.mkQ (β • a)
    rw [map_smul,hβ]
  obtain ⟨b,hb⟩ := h
  refine ⟨β,b,fun i j => ?_⟩
  have he := congrFun (congrFun (congrArg Subtype.val hb) i) j
  change (b i : E) - b j = c.val i j - β • a.val i j at he
  rw [he,Algebra.smul_def]
  abel

end Cover

/-- Transition matrix for a self-extension of a line with transition r. -/
def extension (r a : E) : M (DualNumber E) :=
  !![⟨r,0⟩, ⟨r*a,0⟩; 0, ⟨r,0⟩]

/-- Transition for the infinitesimal deformation of that line. -/
def deform (r c : E) : DualNumber E := ⟨r,r*c⟩

def inclusion (β b : E) : V (DualNumber E) := ![⟨1,-b⟩, ⟨0,β⟩]
def quotient (β b : E) : V (DualNumber E) := ![⟨0,β⟩, ⟨1,b⟩]

theorem inclusion_glue (r a β b d : E) :
    extension r a *ᵥ inclusion β d = deform r (β*a+(b-d)) • inclusion β b := by
  funext i
  fin_cases i <;> apply TrivSqZeroExt.ext <;>
    simp only [mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_mul,DualNumber.snd_mul] <;>
    simp [extension,inclusion,deform]
  all_goals ring

theorem quotient_glue (r a β b d : E) :
    quotient β b ᵥ* extension r a = deform r (β*a+(b-d)) • quotient β d := by
  funext i
  fin_cases i <;> apply TrivSqZeroExt.ext <;>
    simp only [vecMul,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_mul,DualNumber.snd_mul] <;>
    simp [extension,quotient,deform] <;> ring

namespace Cover

variable {S : Cover K E I} {a c : S.cocycles}

/-- A splitting sends the quotient generator to a vector (b,1)
in each local chart. Its compatibility is precisely the coboundary
condition. -/
theorem split_iff (a : S.cocycles) :
    a ∈ LinearMap.range S.coboundary ↔
    ∃ b : ∀ i, S.chart i, ∀ i j, (b j : E) + a.val i j = (b i : E) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun i j => ?_⟩
    have he := congrFun (congrFun (congrArg Subtype.val hb) i) j
    change (b i : E) - b j = a.val i j at he
    rw [← he,add_sub_cancel]
  · rintro ⟨b,hb⟩
    refine ⟨b,Subtype.ext ?_⟩
    funext i j
    exact sub_eq_iff_eq_add.mpr ((hb i j).symm.trans (add_comm _ _))

/-- Regularity of a local map over the dual numbers. -/
def Regular (S : Cover K E I) (v : I → V (DualNumber E)) : Prop :=
  ∀ i k, (v i k).fst ∈ S.chart i ∧ (v i k).snd ∈ S.chart i

/-- Descent condition for a column representing a map from the
deformed line to the constant self-extension. -/
def Subline (r : I → I → E) (a c : S.cocycles) (v : I → V (DualNumber E)) : Prop :=
  S.Regular v ∧ ∀ i j, extension (r i j) (a.val i j) *ᵥ v j =
    deform (r i j) (c.val i j) • v i

/-- Descent condition for a row representing a map to the deformed line. -/
def QuotientLine (r : I → I → E) (a c : S.cocycles) (w : I → V (DualNumber E)) : Prop :=
  S.Regular w ∧ ∀ i j, w i ᵥ* extension (r i j) (a.val i j) =
    deform (r i j) (c.val i j) • w j

/-- Both natural maps of a nonsplit self-extension lift over every
first-order deformation. Their reductions are the original inclusion
and quotient in the chosen local splittings. -/
theorem lifts (hg : Module.finrank K S.HOne = 1)
    (ha : a ∉ LinearMap.range S.coboundary) (c : S.cocycles) (r : I → I → E) :
    ∃ v w : I → V (DualNumber E), Subline r a c v ∧ QuotientLine r a c w ∧
      (∀ i, (fun k => (v i k).fst) = ![1,0]) ∧
      (∀ i, (fun k => (w i k).fst) = ![0,1]) := by
  obtain ⟨β,b,hb⟩ := decompose hg ha c
  let β' := algebraMap K E β
  have hβ (i : I) : β' ∈ S.chart i := (S.chart i).algebraMap_mem β
  refine ⟨fun i => inclusion β' (b i),fun i => quotient β' (b i),⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro i k
    fin_cases k
    · exact ⟨(S.chart i).one_mem,(S.chart i).neg_mem (b i).property⟩
    · exact ⟨(S.chart i).zero_mem,hβ i⟩
  · intro i j
    rw [hb]
    exact inclusion_glue _ _ _ _ _
  · intro i k
    fin_cases k
    · exact ⟨(S.chart i).zero_mem,hβ i⟩
    · exact ⟨(S.chart i).one_mem,(b i).property⟩
  · intro i j
    rw [hb]
    exact quotient_glue _ _ _ _ _
  · intro i
    funext k
    fin_cases k <;> rfl
  · intro i
    funext k
    fin_cases k <;> rfl

end Cover

end BinaryCircle.PlaneSection.Cech
