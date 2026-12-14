import BinaryHecke.Universal
import BinaryHecke.Interpolation

/-!
# First-order representations directly from integral traces

Use the test ring A[ε]/(ε²) for any commutative coefficient algebra A.
A derivation from T to A gives a test map. The separated eigenvalues
of one residual matrix lift by a single linear equation. Specializing
the trace identities produces the residual matrix derivative, including
its prescribed determinant and local constancy. This construction applies
to both the residue field and every quotient by a power of the prime.
-/

noncomputable section

namespace BinaryHecke.TraceLift

open BinaryHecke.Cocycle BinaryHecke.Duality BinaryHecke.GaloisBound
open scoped QuadraticAlgebra

variable {R T S A G : Type*} [CommRing R] [CommRing T] [CommRing S] [CommRing A]
  [Algebra R T] [Algebra R A] [Group G]

/-- Dual numbers, with explicit projections to both coordinates. -/
abbrev Tangent (A : Type*) [CommRing A] := QuadraticAlgebra A 0 0

namespace Tangent

def base (A : Type*) [CommRing A] : Tangent A →ₐ[A] A where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp
  commutes' _ := rfl

theorem reflect (x : Tangent A) (h : IsUnit (base A x)) : IsUnit x := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_def]
  simp only [zero_mul,add_zero,sub_zero]
  exact h.mul h

def slope (A : Type*) [CommRing A] : Tangent A →ₗ[A] A := QuadraticAlgebra.imₗ 0 0

theorem slope_rule : IsDerivation (base A) (slope A) := by
  intro x y
  change (x*y).im = x.re*y.im + y.re*x.im
  simp [mul_comm]

/-- A derivation is a lift of the given character to dual numbers. -/
def test (χ : T →ₐ[R] A) (δ : T →ₗ[R] A) (hδ : IsDerivation χ δ) :
    T →+* Tangent A where
  toFun x := ⟨χ x,δ x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [hδ.map_one_eq_zero]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [hδ x y,mul_comm]

theorem test_scalar (χ : T →ₐ[R] A) (δ : T →ₗ[R] A) (hδ : IsDerivation χ δ) (r : R) :
    test χ δ hδ (algebraMap R T r) = algebraMap A (Tangent A) (algebraMap R A r) := by
  ext <;> simp [test,Differentiate.kills_base hδ]

/-- Two simple roots with product one lift over the dual numbers. -/
theorem pair (x : Tangent A) (u : Aˣ)
    (hx : base A x = u.val + (u⁻¹).val) (hu : IsUnit (u.val - (u⁻¹).val)) :
    ∃ α β : Tangent A, x = α+β ∧ 1 = α*β ∧ base A α=u.val ∧ base A β=(u⁻¹).val := by
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  let a := u.val*x.im*z
  refine ⟨⟨u.val,a⟩, ⟨(u⁻¹).val,x.im-a⟩, ?_, ?_, rfl, rfl⟩
  · apply QuadraticAlgebra.ext hx
    simp
  · ext
    · simp
    · simp only [QuadraticAlgebra.im_one,QuadraticAlgebra.im_mul,zero_mul,add_zero]
      calc
        0 = u.val*x.im*(1-(u.val-(u⁻¹).val)*z) := by rw [hz,sub_self,mul_zero]
        _ = _ := by dsimp [a]; ring

end Tangent

section Local

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace T] [IsTopologicalAddGroup T]

/-- The chosen matrices use only finitely many translates of the trace. -/
theorem Data.locally (d : Data G A) (ht : IsLocallyConstant d.t) :
    IsLocallyConstant d.mat := by
  have hf : IsLocallyConstant d.first :=
    (ht.comp_continuous (continuous_const.mul continuous_id : Continuous (fun g : G => d.h*g))).comp₂
      ht (fun a b => d.z*(a-d.β*b))
  have hx : IsLocallyConstant (fun g => d.mixed g d.s) :=
    (hf.comp_continuous (continuous_id.mul continuous_const : Continuous (fun g : G => g*d.s))).comp₂
      hf (fun a b => a-b*d.first d.s)
  have hy : IsLocallyConstant (fun g => d.mixed d.s g) :=
    (hf.comp_continuous (continuous_const.mul continuous_id : Continuous (fun g : G => d.s*g))).comp₂
      hf (fun a b => a-d.first d.s*b)
  exact ((hf.prodMk hx).prodMk (hy.prodMk ht)).comp fun x =>
    !![x.1.1, x.1.2 * d.r; x.2.1, x.2.2-x.1.1]

/-- An open ideal in the base suffices for every linear functional
with values in any algebra annihilated by that ideal. -/
theorem linear_locally (l : T →ₗ[R] A)
    (hopen : IsOpen ((RingHom.ker (algebraMap R A) • (⊤ : Submodule R T) : Submodule R T) : Set T)) :
    IsLocallyConstant l := by
  let L := RingHom.ker (algebraMap R A) • (⊤ : Submodule R T)
  have hL : L ≤ LinearMap.ker l := by
    apply Submodule.smul_le.mpr
    intro r hr x _
    rw [LinearMap.mem_ker,map_smul,Algebra.smul_def,RingHom.mem_ker.mp hr,zero_mul]
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => y-x) ⁻¹' (L : Set T), hopen.preimage (continuous_id.sub continuous_const),
    Set.mem_preimage.mpr (by rw [sub_self]; exact L.zero_mem), ?_⟩
  intro y hy
  exact sub_eq_zero.mp ((map_sub l y x).symm.trans (LinearMap.mem_ker.mp (hL hy)))

theorem Tangent.test_locally (χ : T →ₐ[R] A) (δ : T →ₗ[R] A) (hδ : IsDerivation χ δ)
    (hopen : IsOpen ((RingHom.ker (algebraMap R A) • (⊤ : Submodule R T) : Submodule R T) : Set T)) :
    IsLocallyConstant (test χ δ hδ) :=
  (linear_locally χ.toLinearMap hopen).comp₂ (linear_locally δ hopen)
    (fun x y => (⟨x,y⟩ : Tangent A))

omit [ContinuousMul G] [TopologicalSpace T] [IsTopologicalAddGroup T] in
theorem locally_coc (ρ : G →* (M T)ˣ) (ρ₀ : G →* (M A)ˣ) (χ : T →ₐ[R] A)
    (δ : T →ₗ[R] A) (ht : IsLocallyConstant (fun g => (ρ g).val))
    (hs : ∀ g, (ρ g).val.map χ = (ρ₀ g).val) :
    IsLocallyConstant (coc ρ₀ (Differentiate.matrix ρ δ)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨U,hU,hx,he⟩ := ht.exists_open x
  refine ⟨U,hU,hx,?_⟩
  intro y hy
  have he' : ρ₀ y = ρ₀ x := Units.ext (by rw [← hs,← hs,he y hy])
  rw [coc,coc,Differentiate.matrix,Differentiate.matrix,he y hy,he']

end Local


section Derivative

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace T] [IsTopologicalAddGroup T]

open Tangent

/-- Pointwise realization over the full operator algebra, for every
derivation at the chosen character. The target algebra may have
nilpotents. No local factor or lift of the representation over T is used. -/
theorem direct_derivative (ι : T →+* S) (hi : Function.Injective ι)
    (χ : T →ₐ[R] A) (π : G →* (M S)ˣ) (π₀ : G →* (M A)ˣ) (t : G → T)
    (hcont : Continuous t)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, χ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Aˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (hu : IsUnit (u.val - (u⁻¹).val))
    (hdet : ∀ g, ∃ r : R, (π g).val.det = ι (algebraMap R T r))
    (hopen : IsOpen ((RingHom.ker (algebraMap R A) • (⊤ : Submodule R T) : Submodule R T) : Set T))
    (δ : T →ₗ[R] A) (hδ : IsDerivation χ δ) :
    ∃ D : G → M A, Deriv π₀ D ∧ IsLocallyConstant (coc π₀ D) ∧
      ∀ g, dtrace D g = δ (t g) := by
  choose c hc using hdet
  let det := algebraMap R T ∘ c
  have hd' (g : G) : ι (det g) = (π g).val.det := (hc g).symm
  let φ := test χ δ hδ
  let σ := (base A).toRingHom
  let t' := φ ∘ t
  have htr (g : G) : σ (t' g) = (π₀ g).val.trace := ht₀ g
  have hsum : base A (t' h) = u.val + (u⁻¹).val := by
    change σ (t' h) = _
    rw [htr,hh,Matrix.trace_fin_two]
    rfl
  obtain ⟨α,β,he,hp,ha,hb⟩ := pair _ u hsum hu
  obtain ⟨z,r,hv⟩ := exists_normalization σ reflect π₀ t' htr h s α β u he hh hs ha hb hu
  have hm : φ (det h) = α*β := by
    have he' : det h = 1 := hi (by rw [hd',hd,map_one])
    rw [he',map_one,hp]
  obtain ⟨ρ,hρ,hdρ⟩ := hv.represent ι hi φ π t det ht hd' (fun _ => rfl) hm
  have hsp (g : G) : (ρ g).val.map (base A) = (π₀ g).val := by
    rw [hρ]
    exact hv.special σ π₀ htr hh hs ha hb g
  have hdetρ (g : G) : ∃ x : A, (ρ g).val.det = algebraMap A (Tangent A) x :=
    ⟨_, (hdρ g).trans (test_scalar χ δ hδ (c g))⟩
  have hl : IsLocallyConstant (fun g => (ρ g).val) := by
    simp only [hρ]
    exact Data.locally _ ((test_locally χ δ hδ hopen).comp_continuous hcont)
  refine ⟨_, Differentiate.derivative slope_rule hsp hdetρ,
    locally_coc _ _ _ _ hl hsp, ?_⟩
  intro g
  rw [Differentiate.trace,hρ,Data.mat_trace]
  rfl

/-- Specializing to the residue field gives the precise hypothesis
needed by the residual cohomology bound. -/
theorem direct_realized {K I : Type*} [Field K] [Algebra R K]
    (ι : T →+* S) (hi : Function.Injective ι)
    (χ : T →ₐ[R] K) (π : G →* (M S)ˣ) (π₀ : G →* (M K)ˣ) (t : G → T)
    (hcont : Continuous t)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, χ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Kˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap K)
    (hu : IsUnit (u.val - (u⁻¹).val))
    (hdet : ∀ g, ∃ r : R, (π g).val.det = ι (algebraMap R T r))
    (hopen : IsOpen ((RingHom.ker (algebraMap R K) • (⊤ : Submodule R T) : Submodule R T) : Set T))
    (v : I → T) (points : I → G) (w : I → R) (hv : ∀ i, v i = w i • t (points i)) :
    Realized (V := ↥(derivations χ)) π₀ (coordinates χ v) points
      (fun i => algebraMap R K (w i)) := by
  intro δ
  obtain ⟨D,hD,hc,htr⟩ := direct_derivative ι hi χ π π₀ t hcont ht ht₀ h s u hd hh hs hu
    hdet hopen δ.val (mem_derivations.mp δ.property)
  refine ⟨D,hD,hc,?_⟩
  intro i
  rw [coordinates_apply,hv,map_smul,htr,Algebra.smul_def]

end Derivative

end BinaryHecke.TraceLift
