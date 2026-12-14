import BinaryHecke.TraceLift
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.Basic

/-!
# Specializing integral traces to an arbitrary test ring

No local factor of the operator algebra is assumed. First adjoin one
formal root of the test characteristic polynomial. Then allow formal
denominators whose values in the test ring are units. Both steps
preserve the injection into the overring of the given representation.
They serve only to prove identities for the explicit matrices in the
test ring. The auxiliary rings do not enter those matrices.
-/

noncomputable section

namespace BinaryHecke.TraceLift

open BinaryHecke.Cocycle

variable {G T S A : Type*} [Group G] [CommRing T] [CommRing S] [CommRing A]

/-- Change scalars of a two-dimensional representation. -/
def pushRep (ι : T →+* S) (ρ : G →* (M T)ˣ) : G →* (M S)ˣ :=
  ((ι.mapMatrix.toMonoidHom.comp (Units.coeHom (M T))).comp ρ).toHomUnits

theorem push_val (ι : T →+* S) (ρ : G →* (M T)ˣ) (g : G) :
    (pushRep ι ρ g).val = ι.mapMatrix (ρ g).val := rfl

theorem push_det (ι : T →+* S) (ρ : G →* (M T)ˣ) (g : G) :
    (pushRep ι ρ g).val.det = ι (ρ g).val.det := (ι.map_det _).symm

theorem push_trace (ι : T →+* S) (ρ : G →* (M T)ˣ) (g : G) :
    (pushRep ι ρ g).val.trace = ι (ρ g).val.trace := by
  rw [push_val, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

namespace Data

def push (d : Data G T) (φ : T →+* A) : Data G A :=
  ⟨φ ∘ d.t, d.h, d.s, φ d.α, φ d.β, φ d.z, φ d.r⟩

theorem push_first (d : Data G T) (φ : T →+* A) (g : G) :
    (d.push φ).first g = φ (d.first g) := by simp [push,first]

theorem push_mixed (d : Data G T) (φ : T →+* A) (g k : G) :
    (d.push φ).mixed g k = φ (d.mixed g k) := by rw [mixed,mixed,map_sub,map_mul,
      push_first,push_first,push_first]

theorem push_mat (d : Data G T) (φ : T →+* A) (g : G) :
    (d.push φ).mat g = φ.mapMatrix (d.mat g) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,push_first,push_mixed,show (d.push φ).s = d.s from rfl,
      show (d.push φ).r = φ d.r from rfl,show (d.push φ).t g = φ (d.t g) from rfl]

theorem Valid.push {d : Data G T} (h : d.Valid) (φ : T →+* A) : (d.push φ).Valid := by
  constructor
  · change φ (d.t d.h) = _
    rw [h.roots,map_add]
    rfl
  · change (φ d.α-φ d.β)*φ d.z=1
    rw [← map_sub,← map_mul,h.inv_delta,map_one]
  · rw [push_mixed]
    change φ (d.mixed d.s d.s) * φ d.r = 1
    rw [← map_mul,h.inv_mixed,map_one]

private theorem inverse_lift (φ : T →+* A) (href : ∀ x, IsUnit (φ x) → IsUnit x)
    (x : T) (y : A) (hy : φ x * y = 1) :
    ∃ z : T, x*z=1 ∧ φ z = y := by
  have hu : IsUnit (φ x) := isUnit_of_mul_isUnit_left (hy.symm ▸ isUnit_one)
  obtain ⟨z,hz⟩ := (href x hu).exists_right_inv
  exact ⟨z,hz,hu.mul_left_cancel (by rw [← map_mul,hz,map_one,hy])⟩

theorem Valid.lift {d : Data G A} (h : d.Valid) (φ : T →+* A)
    (href : ∀ x, IsUnit (φ x) → IsUnit x) (t : G → T)
    (ht : ∀ g, φ (t g) = d.t g) (α β : T)
    (he : t d.h=α+β) (ha : φ α=d.α) (hb : φ β=d.β) :
    ∃ z r : T, (Data.mk t d.h d.s α β z r).Valid ∧
      (Data.mk t d.h d.s α β z r).push φ = d := by
  obtain ⟨z,hz,hz'⟩ := inverse_lift φ href (α-β) d.z
    (by rw [map_sub,ha,hb,h.inv_delta])
  let D : Data G T := ⟨t,d.h,d.s,α,β,z,0⟩
  have hm : φ (D.mixed d.s d.s) = d.mixed d.s d.s := by
    simp only [D,mixed,first,map_mul,map_sub,hz',hb,ht]
  obtain ⟨r,hr,hr'⟩ := inverse_lift φ href (D.mixed d.s d.s) d.r
    (by rw [hm,h.inv_mixed])
  refine ⟨z,r,⟨he,hz,hr⟩,?_⟩
  have hcomp : φ ∘ t = d.t := funext ht
  simp only [Data.push,ha,hb,hz',hr',hcomp]

/-- The specified test matrices form a representation and carry the
specified determinant. Their traces agree by `Data.mat_trace`. -/
def Represents (d : Data G A) (det : G → A) : Prop :=
  ∃ ρ : G →* (M A)ˣ, (∀ g, (ρ g).val = d.mat g) ∧ (∀ g, (ρ g).val.det = det g)

theorem Valid.represent_reflect {d : Data G A} (h : d.Valid)
    (ι : T →+* S) (hi : Function.Injective ι)
    (φ : T →+* A) (href : ∀ x, IsUnit (φ x) → IsUnit x)
    (π : G →* (M S)ˣ) (t det : G → T)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (hd : ∀ g, ι (det g) = (π g).val.det)
    (hφ : ∀ g, φ (t g) = d.t g) (α β : T)
    (he : t d.h=α+β) (hm : det d.h=α*β) (ha : φ α=d.α) (hb : φ β=d.β) :
    d.Represents (φ ∘ det) := by
  obtain ⟨z,r,hD,hD'⟩ := h.lift φ href t hφ α β he ha hb
  obtain ⟨ρ,hρ,_,hdet⟩ := hD.realize ι hi π ht (by dsimp; rw [← hm,hd])
  refine ⟨pushRep φ ρ, ?_, ?_⟩
  · intro g
    rw [push_val,hρ, ← push_mat,hD']
  · intro g
    rw [push_det,hi ((hdet g).trans (hd g).symm)]
    rfl

end Data

section Fractions

/-- The denominators that are legal in the chosen test ring. -/
def denominators (φ : T →+* A) : Submonoid T where
  carrier := {x | IsUnit (φ x)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change IsUnit (φ (x*y))
    rw [map_mul]
    exact IsUnit.mul hx hy

theorem den_unit (φ : T →+* A) (y : denominators φ) : IsUnit (φ y.val) := y.property

theorem lift_reflect (φ : T →+* A) {W : Type*} [CommRing W] [Algebra T W]
    [IsLocalization (denominators φ) W] (w : W)
    (hw : IsUnit (IsLocalization.lift (den_unit φ) w)) : IsUnit w := by
  obtain ⟨⟨x,y⟩,he⟩ := IsLocalization.surj (denominators φ) w
  have hx : IsUnit (φ x) := by
    rw [← IsLocalization.lift_eq (S := W) (den_unit φ) x, ← he,map_mul,
      IsLocalization.lift_eq]
    exact hw.mul (den_unit φ y)
  apply isUnit_of_mul_isUnit_left (y := algebraMap T W y.val)
  rw [he]
  exact IsLocalization.map_units W (⟨x,hx⟩ : denominators φ)

/-- After admitting legal denominators, injectivity into the generic
coefficient ring is preserved. No projection to a local factor of T
or finiteness of the coefficient rings occurs here. -/
theorem Data.Valid.represent_roots {d : Data G A} (h : d.Valid)
    (ι : T →+* S) (hi : Function.Injective ι)
    (φ : T →+* A) (π : G →* (M S)ˣ) (t det : G → T)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (hd : ∀ g, ι (det g) = (π g).val.det)
    (hφ : ∀ g, φ (t g) = d.t g) (α β : T)
    (he : t d.h=α+β) (hm : det d.h=α*β) (ha : φ α=d.α) (hb : φ β=d.β) :
    d.Represents (φ ∘ det) := by
  let V := denominators φ
  let f := algebraMap T (Localization V)
  let g := algebraMap S (Localization (V.map ι))
  let ι' : Localization V →+* Localization (V.map ι) :=
    IsLocalization.map (Localization (V.map ι)) ι V.le_comap_map
  let ψ : Localization V →+* A := IsLocalization.lift (den_unit φ)
  have hi' : Function.Injective ι' :=
    IsLocalization.map_injective_of_injective V (Localization V) _ hi
  have heval (x : T) : ι' (f x) = g (ι x) := IsLocalization.map_eq _ x
  have hψ (x : T) : ψ (f x) = φ x := IsLocalization.lift_eq _ x
  have hdet : φ ∘ det = ψ ∘ (f ∘ det) := funext fun x => (hψ _).symm
  rw [hdet]
  apply h.represent_reflect ι' hi' ψ (lift_reflect φ) (pushRep g π)
    (f ∘ t) (f ∘ det) _ _ _ (f α) (f β)
  · rw [Function.comp_apply,he,map_add]
  · rw [Function.comp_apply,hm,map_mul]
  · rw [hψ,ha]
  · rw [hψ,hb]
  · intro a
    rw [Function.comp_apply,heval,ht,push_trace]
  · intro a
    rw [Function.comp_apply,heval,hd,push_det]
  · intro a
    rw [Function.comp_apply,hψ,hφ]

end Fractions

section Quadratic
open scoped QuadraticAlgebra

/-- Extend scalars in the free quadratic algebra. -/
def quadMap (ι : T →+* S) (a b : T) :
    QuadraticAlgebra T a b →+* QuadraticAlgebra S (ι a) (ι b) where
  toFun x := ⟨ι x.re, ι x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem quadMap_injective (ι : T →+* S) (hi : Function.Injective ι) (a b : T) :
    Function.Injective (quadMap ι a b) := by
  intro x y h
  exact QuadraticAlgebra.ext (hi (congrArg QuadraticAlgebra.re h))
    (hi (congrArg QuadraticAlgebra.im h))

/-- Specialize the formal root to a given root in the test ring. -/
def quadEval (φ : T →+* A) (a b : T) (x : A) (hx : x*x = φ a + φ b*x) :
    QuadraticAlgebra T a b →+* A where
  toFun y := φ y.re + φ y.im * x
  map_zero' := by simp
  map_one' := by simp
  map_add' y z := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,map_add]; ring
  map_mul' y z := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,map_mul,map_add]
    apply sub_eq_zero.mp
    trans φ y.im * φ z.im * (φ a + φ b*x - x*x)
    · ring
    · rw [hx,sub_self,mul_zero]

/-- Explicit integral realization of specialized trace data, without
choosing a local direct factor or lifting any root to the original ring.
Only the two normalizing scalars in the test ring must be invertible.
The determinant is forced for every element by the generic representation. -/
theorem Data.Valid.represent {d : Data G A} (h : d.Valid)
    (ι : T →+* S) (hi : Function.Injective ι)
    (φ : T →+* A) (π : G →* (M S)ˣ) (t det : G → T)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (hd : ∀ g, ι (det g) = (π g).val.det)
    (hφ : ∀ g, φ (t g) = d.t g) (hm : φ (det d.h)=d.α*d.β) :
    d.Represents (φ ∘ det) := by
  let a := -det d.h
  let b := t d.h
  let f := algebraMap T (QuadraticAlgebra T a b)
  let g := algebraMap S (QuadraticAlgebra S (ι a) (ι b))
  let α : QuadraticAlgebra T a b := QuadraticAlgebra.omega
  let β := f b - α
  let ι' := quadMap ι a b
  have hx : d.α*d.α = φ a + φ b*d.α := by
    dsimp only [a,b]
    rw [map_neg,hm,hφ,h.roots]
    ring
  let ψ := quadEval φ a b d.α hx
  have heval (x : T) : ι' (f x) = g (ι x) := by ext <;> simp [ι',quadMap,f,g]
  have hψ (x : T) : ψ (f x) = φ x := by simp [ψ,quadEval,f]
  have hα : ψ α = d.α := by simp [ψ,quadEval,α]
  have hdet : φ ∘ det = ψ ∘ (f ∘ det) := funext fun x => (hψ _).symm
  rw [hdet]
  refine h.represent_roots ι' (quadMap_injective ι hi a b) ψ (pushRep g π)
    (f ∘ t) (f ∘ det) ?_ ?_ ?_ α β ?_ ?_ hα ?_
  · intro u
    rw [Function.comp_apply,heval,push_trace]
    exact congrArg g (ht u)
  · intro u
    rw [Function.comp_apply,heval,push_det]
    exact congrArg g (hd u)
  · intro u
    rw [Function.comp_apply,hψ,hφ]
  · change f b = α + (f b - α)
    ring
  · change f (det d.h) = α * (f b - α)
    have ha : α * α = f a + f b * α := QuadraticAlgebra.omega_mul_omega_eq_algebraMap
    rw [mul_sub,ha,show f a = -f (det d.h) from map_neg f _]
    ring
  · change ψ (f (t d.h) - α) = _
    rw [map_sub,hψ,hφ,h.roots,hα]
    ring

end Quadratic
end BinaryHecke.TraceLift
