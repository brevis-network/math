import BinaryCircle.PlaneCech
import BinaryCircle.PlaneDual

/-!
# From Čech lifts to contact of the two determinant arrows

For the first arrow, compose the lifted quotient with the moving
embedding. The resulting rank-one matrix is in the pencil and its
adjugate kills the moving embedding. For the second arrow, compose
the lifted subline with the elementary modification. The two flag
conditions give the kernel equations over the dual numbers.
-/

noncomputable section

namespace BinaryCircle.PlaneSection.Cech

open Matrix

variable {K E I : Type*} [Field K] [Field E] [Algebra K E]

/-- Extend the coefficient field of a dual number. -/
def extend (K E : Type*) [Field K] [Field E] [Algebra K E] :
    DualNumber K →+* DualNumber E where
  toFun x := ⟨algebraMap K E x.fst,algebraMap K E x.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap K E) x.fst y.fst
    · exact map_add (algebraMap K E) x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x.fst y.fst
    · change algebraMap K E (x.fst*y.snd+x.snd*y.fst) = _ * _ + _ * _
      rw [map_add,map_mul,map_mul]
      rfl

def combination (J : Fin 2 → M (DualNumber E)) (x : V (DualNumber K)) :
    M (DualNumber E) :=
  extend K E (x 0) • J 0 + extend K E (x 1) • J 1

theorem combination_zero (J : Fin 2 → M (DualNumber E)) (x : V (DualNumber K))
    (hx : (fun k => (x k).fst) = 0) (i j : Fin 2) :
    ((combination J x) i j).fst = 0 := by
  have hz (k : Fin 2) : (extend K E (x k)).fst = 0 := by
    change algebraMap K E (x k).fst = 0
    rw [show (x k).fst = 0 from congrFun hx k,map_zero]
  simp only [combination,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_mul,hz,zero_mul,zero_add]

theorem adjugate_outer {R : Type*} [CommRing R] (v w : V R) :
    (vecMulVec v w).adjugate *ᵥ v = 0 := by
  funext i
  fin_cases i <;> simp [adjugate_fin_two,vecMulVec_apply,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

namespace Cover

variable {S : Cover K E I} {a c : S.cocycles} {r : I → I → E}

/-- Regularity of local matrix entries over the dual numbers. -/
def RegularMatrix (S : Cover K E I) (f : I → M (DualNumber E)) : Prop :=
  ∀ i k l, (f i k l).fst ∈ S.chart i ∧ (f i k l).snd ∈ S.chart i

/-- Global maps from the self-extension into a target with transition R. -/
def MapsTo (r : I → I → E) (a : S.cocycles) (R : I → I → M (DualNumber E))
    (f : I → M (DualNumber E)) : Prop :=
  S.RegularMatrix f ∧ ∀ i j, R i j * f j = f i * extension (r i j) (a.val i j)

/-- Global sections of the target tensored with the dual of the moving line. -/
def Section (r : I → I → E) (c : S.cocycles) (R : I → I → M (DualNumber E))
    (u : I → V (DualNumber E)) : Prop :=
  S.Regular u ∧ ∀ i j, R i j *ᵥ u j = deform (r i j) (c.val i j) • u i

theorem regular_mul {i : I} {x y : DualNumber E}
    (hx : x.fst ∈ S.chart i ∧ x.snd ∈ S.chart i)
    (hy : y.fst ∈ S.chart i ∧ y.snd ∈ S.chart i) :
    (x*y).fst ∈ S.chart i ∧ (x*y).snd ∈ S.chart i :=
  ⟨(S.chart i).mul_mem hx.1 hy.1,(S.chart i).add_mem
    ((S.chart i).mul_mem hx.1 hy.2) ((S.chart i).mul_mem hx.2 hy.1)⟩

variable {R : I → I → M (DualNumber E)} {u v : I → V (DualNumber E)}
  {f : I → M (DualNumber E)}

/-- A quotient to the moving line followed by a section. -/
theorem Section.compose (hu : Section r c R u) (hv : QuotientLine r a c v) :
    MapsTo r a R (fun i => vecMulVec (u i) (v i)) := by
  refine ⟨fun i k l => regular_mul (hu.1 i k) (hv.1 i l),fun i j => ?_⟩
  rw [mul_vecMulVec,vecMulVec_mul,hu.2,hv.2,smul_vecMulVec,vecMulVec_smul]

/-- A moving subline followed by a fixed bundle inclusion. -/
theorem MapsTo.compose (hf : MapsTo r a R f) (hv : Subline r a c v) :
    Section r c R (fun i => f i *ᵥ v i) := by
  refine ⟨?_,fun i j => ?_⟩
  · intro i k
    have h (l : Fin 2) := regular_mul (hf.1 i k l) (hv.1 i l)
    simp only [mulVec,dotProduct,Fin.sum_univ_two,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add]
    exact ⟨(S.chart i).add_mem (h 0).1 (h 1).1,(S.chart i).add_mem (h 0).2 (h 1).2⟩
  · rw [mulVec_mulVec,hf.2,← mulVec_mulVec,hv.2,mulVec_smul]

/-- Coordinates of the first arrow. The span condition is ordinary
generation of the space of maps by a basis, after extending scalars
to the dual numbers. Evaluation takes place on one generic chart. -/
structure FirstBasis (A : M (PowerSeries K)) (r : I → I → E) (a c : S.cocycles) where
  chart : I
  target : I → I → M (DualNumber E)
  embedding : I → V (DualNumber E)
  global : Section r c target embedding
  nonzero : ∃ k, (embedding chart k).fst ≠ 0
  maps : Fin 2 → M (DualNumber E)
  span : ∀ g, MapsTo r a target g → ∃ x : V (DualNumber K), combination maps x = g chart
  eval : V (DualNumber K) →ₛₗ[extend K E] V (DualNumber E)
  inj : Function.Injective eval
  columns : ∀ j, eval ((jet A).col j) = (maps j).adjugate *ᵥ embedding chart

variable {A : M (PowerSeries K)}

theorem FirstBasis.apply (H : FirstBasis A r a c) (x : V (DualNumber K)) :
    H.eval (jet A *ᵥ x) = (combination H.maps x).adjugate *ᵥ H.embedding H.chart := by
  have he : jet A *ᵥ x =
      x 0 • (jet A).col 0 + x 1 • (jet A).col 1 := by
    funext i
    simp [mulVec,dotProduct,Fin.sum_univ_two,col,mul_comm]
  rw [he,map_add,LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ,H.columns,H.columns,
    combination,adjugate_linear,add_mulVec,smul_mulVec,smul_mulVec]

/-- The adjugate of the lifted quotient followed by the moving
embedding kills the latter. Its coefficients are primitive since the
outer product has nonzero reduction. -/
theorem FirstBasis.contact (H : FirstBasis A r a c) (hg : Module.finrank K S.HOne = 1)
    (ha : a ∉ LinearMap.range S.coboundary) : Contact A := by
  obtain ⟨_,w,_,hw,_,hred⟩ := lifts hg ha c r
  obtain ⟨x,hx⟩ := H.span _ (H.global.compose hw)
  refine Contact.of_dual (v:=x) ?_ (H.inj ?_)
  · intro hz
    obtain ⟨k,hk⟩ := H.nonzero
    have he := combination_zero H.maps x hz k 1
    have h₁ : (w H.chart 1).fst = 1 := congrFun (hred H.chart) 1
    rw [hx,vecMulVec_apply,TrivSqZeroExt.fst_mul,h₁,mul_one] at he
    exact hk he
  · rw [H.apply,hx,adjugate_outer,map_zero]

/-- A vector reducing to zero stays so under any semilinear basis
evaluation over the dual numbers. -/
theorem reduced_zero (F : V (DualNumber K) →ₛₗ[extend K E] V (DualNumber E))
    (x : V (DualNumber K)) (hx : (fun k => (x k).fst) = 0) (i : Fin 2) :
    (F x i).fst = 0 := by
  let e : DualNumber K := ⟨0,1⟩
  let y : V (DualNumber K) := fun k => ⟨(x k).snd,0⟩
  have he : x = e • y := by
    funext k
    have h : (x k).fst = 0 := congrFun hx k
    rw [Pi.smul_apply,smul_eq_mul]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,h]
      exact (zero_mul _).symm
    · rw [DualNumber.snd_mul]
      change (x k).snd = 0 * 0 + 1 * (x k).snd
      simp
  have hz : (extend K E e).fst = 0 := map_zero (algebraMap K E)
  rw [he,LinearMap.map_smulₛₗ,Pi.smul_apply,smul_eq_mul,TrivSqZeroExt.fst_mul,hz,zero_mul]

/-- Coordinates of the second arrow. The given inclusion is the fixed
modification into the target bundle. Evaluation of a regular local
vector in its image therefore belongs to the prescribed flag. -/
structure SecondBasis (A : M (PowerSeries K)) (r : I → I → E) (a c : S.cocycles) where
  chart : I
  target : I → I → M (DualNumber E)
  inclusion : I → M (DualNumber E)
  global : MapsTo r a target inclusion
  nonzero : ∃ k, (inclusion chart k 0).fst ≠ 0
  eval : I → V (DualNumber K) →ₛₗ[extend K E] V (DualNumber E)
  span : ∀ g, Section r c target g → ∃ x, ∀ i, eval i x = g i
  atChart : Fin 2 → I
  point : Fin 2 → V (DualNumber E) → V (DualNumber K)
  flag : Fin 2 → V (DualNumber K)
  incidence : ∀ s (w : V (DualNumber E)),
    (∀ k, (w k).fst ∈ S.chart (atChart s) ∧ (w k).snd ∈ S.chart (atChart s)) →
    ∃ t : DualNumber K, point s (inclusion (atChart s) *ᵥ w) = t • flag s
  rows : ∀ s x, (jet A *ᵥ x) s = wedge (point s (eval (atChart s) x)) (flag s)

/-- The lifted subline is a primitive element of the kernel over the
dual numbers after passing through the modification. -/
theorem SecondBasis.contact (H : SecondBasis A r a c) (hg : Module.finrank K S.HOne = 1)
    (ha : a ∉ LinearMap.range S.coboundary) : Contact A := by
  obtain ⟨v,_,hv,_,hred,_⟩ := lifts hg ha c r
  obtain ⟨x,hx⟩ := H.span _ (H.global.compose hv)
  refine Contact.of_dual (v:=x) ?_ ?_
  · intro hz
    obtain ⟨k,hk⟩ := H.nonzero
    have he := reduced_zero (H.eval H.chart) x hz k
    have h₀ : (v H.chart 0).fst = 1 := congrFun (hred H.chart) 0
    have h₁ : (v H.chart 1).fst = 0 := congrFun (hred H.chart) 1
    rw [hx] at he
    simp only [mulVec,dotProduct,Fin.sum_univ_two,TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul,h₀,h₁,mul_one,mul_zero,add_zero] at he
    exact hk he
  · funext s
    obtain ⟨t,ht⟩ := H.incidence s _ (hv.1 (H.atChart s))
    rw [H.rows,hx,ht]
    simp only [wedge,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

end Cover

end BinaryCircle.PlaneSection.Cech
