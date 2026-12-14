import BinaryHecke.NeighborPair
import BinaryHecke.GeometricPair

/-!
# The integral cusp lattice from finite geometric charts

A chart gives the integral coefficient average and the pointwise local
modifications. The chart relations for pairs of flags are imposed only
integrally. Reduction of their finite sums gives the Fourier relations
over the residue field. The only values of a cusp function needed to
evaluate its first coefficient are the split and nonsplit columns.
-/

noncomputable section

namespace BinaryHecke.Neighbors

open Module Matrix Support Sparse Duality Fourier IsLocalRing

variable {R Ω C T I F : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  [CommRing T] [Fintype I] [DecidableEq I]
  {K : (Ω → R) →ₗ[R] C} {τ : End R (Ω → R)}
  [Module T (cusp K τ)]

universe u

/-- Data for the integral Fourier argument, indexed by the bounded
effective divisors supported on the chosen good places. -/
structure Charts (K : (Ω → R) →ₗ[R] C) (τ : End R (Ω → R)) [Module T (cusp K τ)]
    (v : I → T) (d : I → ℕ) (q : ℕ) (s n : Ω) where
  k : Type u
  [field : Field k]
  [finite : Fintype k]
  [binary : CharP k 2]
  card : Fintype.card k = q
  E : Type u
  V : Type u
  ev : cusp K τ →ₗ[R] E → R
  mark : Ω → E
  point : ∀ f x, ev f (mark x) = f.val x
  graph : Graph V E
  σ : V → Rˣ
  sign : ∀ f, HasSign graph σ (ev f)
  bound : ∀ f e, 2 < graph.height (graph.source e) → ev f e = 0
  models : Divisor.Index d 11 → Model.{u} k E
  modifications : Divisor.Modifications.{u} (fun i => (-1:R) ^ d i) v models ev
  geometry : Divisor.Geometry.{u} models ev graph
  phase : (models (Divisor.empty d 11)).X ≃ₗ[k] k
  phase_eq : ∀ x, (models (Divisor.empty d 11)).phase x = phase x
  split : ∀ f, ev f ((models (Divisor.empty d 11)).edge 0) = f.val s
  nonsplit : ∀ f x, x ≠ 0 → ev f ((models (Divisor.empty d 11)).edge x) = f.val n

attribute [instance] Charts.field Charts.finite Charts.binary

namespace Charts

variable {v : I → T} {d : I → ℕ} {q : ℕ} {s n : Ω} (H : Charts.{u} K τ v d q s n)

/-- First coefficient of the integral cusp lattice. -/
abbrev first (h₂ : IsUnit (2:R)) : Dual R (cusp K τ) :=
  Divisor.normalized h₂ H.models H.ev (Divisor.empty d 11)

theorem first_eq (h₂ : IsUnit (2:R)) (f : cusp K τ) :
    f.val s - f.val n = (q:R) * H.first h₂ f := by
  have he := Divisor.normalized_spec h₂ H.models H.ev (Divisor.empty d 11) f
  simp only [H.phase_eq] at he
  rw [Whittaker.split_sum h₂ (sign_trace H.k R) H.phase _
    (H.split f) (H.nonsplit f), Fintype.card_congr H.phase.toEquiv, H.card] at he
  exact he

variable [IsLocalRing R]

/-- The residue vectors used for the Fourier separation argument. -/
abbrev Residue (K : (Ω → R) →ₗ[R] C) (τ : End R (Ω → R)) :=
  TensorProduct R (ResidueField R) (cusp K τ)

/-- Reduction of integral cusp vectors in the tensor-product presentation. -/
abbrev project (K : (Ω → R) →ₗ[R] C) (τ : End R (Ω → R)) :
    cusp K τ →ₗ[R] Residue K τ := TensorProduct.mk R (ResidueField R) (cusp K τ) 1

theorem base : IsBaseChange (ResidueField R) (project K τ) := TensorProduct.isBaseChange _ _ _

/-- Every vector of the reduced cusp lattice has an integral lift. -/
theorem lift : Function.Surjective (project K τ) :=
  baseChange_surjective residue_surjective base

/-- Reduce each evaluation functional by extending scalars. -/
def evRed : Residue K τ →ₗ[ResidueField R] H.E → ResidueField R :=
  base.lift ((reduce R (ResidueField R) H.E).comp H.ev)

theorem evRed_apply (f : cusp K τ) (e : H.E) :
    H.evRed (project K τ f) e = algebraMap R (ResidueField R) (H.ev f e) :=
  congrFun (base.lift_eq ((reduce R (ResidueField R) H.E).comp H.ev) f) e

/-- Every geometric transport identity remains valid on the residue
module, since the identities are pointwise on integral vectors. -/
theorem geometryRed : Divisor.Geometry.{u} H.models H.evRed H.graph := by
  intro e e' he hb
  obtain ⟨P,hP⟩ := H.geometry e e' he hb
  refine ⟨P, ?_⟩
  intro x hx hx'
  obtain ⟨c,hc,hl⟩ := hP x hx hx'
  refine ⟨c, ?_, hl⟩
  intro y hy hdeg
  obtain ⟨m,r,θ,hsize,hθ,heq⟩ := hc y hy hdeg
  refine ⟨m,algebraMap R (ResidueField R) r,θ,hsize,hθ,?_⟩
  intro f z
  obtain ⟨f,rfl⟩ := lift f
  rw [H.evRed_apply, H.evRed_apply, heq, map_mul]

theorem signRed (f : Residue K τ) :
    HasSign H.graph (fun x =>
      Units.map (algebraMap R (ResidueField R)).toMonoidHom (H.σ x)) (H.evRed f) := by
  obtain ⟨f,rfl⟩ := lift f
  intro e
  rw [H.evRed_apply,H.evRed_apply,H.sign f e,map_mul]
  rfl

theorem boundRed (f : Residue K τ) (e : H.E) (hb : 2 < H.graph.height (H.graph.source e)) :
    H.evRed f e = 0 := by
  obtain ⟨f,rfl⟩ := lift f
  rw [H.evRed_apply, H.bound f e hb, map_zero]

/-- The normalized point representatives detect the image of the residue
module. Injectivity uses saturation of the integral equations. -/
theorem injectiveRed (r : R) (hr : Function.Injective fun x : R => r * x)
    (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ z, algebraMap R (ResidueField R) z = 0 ↔ r ∣ z) :
    Function.Injective H.evRed := by
  intro f g he
  obtain ⟨f,rfl⟩ := lift f
  obtain ⟨g,rfl⟩ := lift g
  apply evaluation_injective base residue_surjective r hr hC hker
  rw [evaluation_apply, evaluation_apply]
  funext t
  have he' := congrFun he (H.mark t)
  rwa [H.evRed_apply,H.evRed_apply,H.point,H.point] at he'

variable [Algebra R T] [IsScalarTower R T (cusp K τ)] [FaithfulSMul T (cusp K τ)]
  [IsDomain R] [IsPrincipalIdealRing R] [Fintype F]

/-- The integral pairing criterion, with its arithmetic assumptions
restricted to the two units and the principal residue modulus. -/
theorem integral (ι : F ↪ Ω)
    (hsupp : ∀ f : cusp K τ, ∀ t ∉ Set.range ι, f.val t = 0)
    (hd : ∀ i, 0 < d i) (h₂ : IsUnit (2:R))
    (r : R) (hr : r ≠ 0) (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ z, algebraMap R (ResidueField R) z = 0 ↔ r ∣ z) :
    IntegralData (H.first h₂)
      (Divisor.hecke (d:=d) (N:=11) (q:R) (fun i => (-1:R)^d i) v) v := by
  obtain ⟨hfin,hfree⟩ := cusp_finite_free ι hsupp
  have h := Divisor.integral_of_geometry hd (by decide : 11 ≤ 11) h₂ H.modifications
    H.geometryRed base H.evRed_apply
    (H.injectiveRed r (fun _ _ he => mul_left_cancel₀ hr he) hC hker) H.signRed H.boundRed
  rw [H.card] at h
  exact h

end Charts

end BinaryHecke.Neighbors
