import BinaryHecke.Support

/-!
# Integral origin of the support equations

A difference of two integral Hecke operators with equal constant terms sends
the negative-sign projection of every finitely supported function to the
integral cusp lattice. Reduction of this identity gives the image condition
used in `Support.Realization`. Saturation of the lattice itself follows from
torsion freeness of the ambient functions and of the constant-term target.
-/

namespace BinaryHecke.Support

open Module

variable {R X C : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup C] [Module R C]

/-- Integral functions with zero constant terms and the specified sign. -/
def cusp (K : X →ₗ[R] C) (τ : End R X) : Submodule R X where
  carrier := {x | K x = 0 ∧ τ x = -x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨by rw [map_add, hx, hy, zero_add], by rw [map_add, sx, sy, neg_add]⟩
  smul_mem' := by
    rintro a x ⟨hx,sx⟩
    exact ⟨by rw [map_smul, hx, smul_zero], by rw [map_smul, sx, smul_neg]⟩

@[simp] theorem mem_cusp {K : X →ₗ[R] C} {τ : End R X} {x : X} :
    x ∈ cusp K τ ↔ K x = 0 ∧ τ x = -x := Iff.rfl

theorem saturated {K : X →ₗ[R] C} {τ : End R X} {r : R}
    (hX : Function.Injective fun x : X => r • x)
    (hC : Function.Injective fun c : C => r • c)
    {x : X} (hx : r • x ∈ cusp K τ) : x ∈ cusp K τ := by
  obtain ⟨h,s⟩ := mem_cusp.mp hx
  rw [map_smul] at h s
  exact ⟨hC (h.trans (smul_zero _).symm), hX (s.trans (smul_neg _ _).symm)⟩

/-- The numerator of the sign projection suffices. The factor two will
only be inverted after passing to the coefficient ring of the equations. -/
theorem cuspidal_difference (K : X →ₗ[R] C) (τ B B' : End R X)
    (hτ : Function.Involutive τ)
    (hB : ∀ x, τ (B x) = B (τ x)) (hB' : ∀ x, τ (B' x) = B' (τ x))
    (hk : ∀ x, K (B x) = K (B' x)) (x : X) :
    B (x - τ x) - B' (x - τ x) ∈ cusp K τ := by
  refine ⟨by rw [map_sub, hk, sub_self], ?_⟩
  have hs : τ (x - τ x) = -(x - τ x) := by rw [map_sub, hτ x, neg_sub]
  rw [map_sub, hB, hB', hs, map_neg, map_neg, neg_sub]
  abel

variable {A V W Z I Y S : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z]
  [AddCommGroup Y] [Module A Y] [Module R Y]
  [AddCommGroup S] [Module A S] [Module R S]

/-- Compatibility of the finite support rows with reduction of the
integral action on the ambient module `X` of all test functions.
`Y` is its reduction and `S` is the reduction of the integral cusp lattice. -/
structure Restriction (D : Frame A V W Z I) (incl : S →ₗ[A] V) (K : X →ₗ[R] C)
    (τ : End R X) (B : I → End R X) (Y : Type*) [AddCommGroup Y] [Module A Y] [Module R Y] where
  obs : W →ₗ[A] Y
  injective : Function.Injective obs
  red : X →ₗ[R] Y
  onCusp : cusp K τ →ₗ[R] S
  compatible : ∀ f, red f.val = obs (D.extend (incl (onCusp f)))
  lift : ∀ x, ∃ f, red f = obs (D.extend x)
  signed : ∀ f x, red f = obs (D.extend x) → D.sign x = 0 → red (τ f) = -red f
  actions : ∀ i f x, red f = obs (D.extend x) → red (B i f) = obs (D.op i x)

namespace Restriction

variable {D : Frame A V W Z I} {incl : S →ₗ[A] V} {K : X →ₗ[R] C}
  {τ : End R X} {B : I → End R X} (H : Restriction D incl K τ B Y)

include H

/-- To lift the difference applied to a signed vector, choose an arbitrary
integral lift. The negative-sign projection of that lift reduces to twice
the given vector, even when the original lift does not have the right sign. -/
theorem image (h₂ : IsUnit (2:A)) (i j : I) (hτ : Function.Involutive τ)
    (hi : ∀ x, τ (B i x) = B i (τ x)) (hj : ∀ x, τ (B j x) = B j (τ x))
    (hk : ∀ x, K (B i x) = K (B j x))
    (x : V) (hs : D.sign x = 0) :
    ∃ y, D.op i x - D.op j x = D.extend (incl y) := by
  obtain ⟨f,hf⟩ := H.lift x
  have hproj : H.red (f - τ f) = H.obs (D.extend ((2:A) • x)) := by
    rw [map_sub, H.signed f x hf hs, sub_neg_eq_add, hf, two_smul A x, map_add, map_add]
  let g : cusp K τ := ⟨_, cuspidal_difference K τ (B i) (B j) hτ hi hj hk f⟩
  have h : (2:A) • (D.op i x - D.op j x) = D.extend (incl (H.onCusp g)) := by
    apply H.injective
    rw [← H.compatible]
    change _ = H.red (B i (f - τ f) - B j (f - τ f))
    rw [map_sub, H.actions i _ _ hproj, H.actions j _ _ hproj, map_smul (D.op i),
      map_smul (D.op j), smul_sub, map_sub]
  obtain ⟨u,hu⟩ := h₂.exists_left_inv
  refine ⟨u • H.onCusp g, ?_⟩
  rw [map_smul, map_smul, ← h, ← mul_smul, hu, one_smul]

/-- Injectivity of the reduced inclusion follows from integral saturation.
The modulus `r` may be a prime power. -/
theorem incl_injective (r : R)
    (hX : Function.Injective fun x : X => r • x)
    (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ f, H.red f = 0 → ∃ x, r • x = f)
    (hlift : Function.Surjective H.onCusp)
    (hann : ∀ s : S, r • s = 0) : Function.Injective incl := by
  suffices h : ∀ s, incl s = 0 → s = 0 by
    intro s t he
    exact sub_eq_zero.mp (h (s-t) (by rw [map_sub, he, sub_self]))
  intro s hs
  obtain ⟨f,rfl⟩ := hlift s
  have hr : H.red f.val = 0 := by rw [H.compatible, hs, map_zero, map_zero]
  obtain ⟨x,hx⟩ := hker _ hr
  have hx' : r • x ∈ cusp K τ := hx.symm ▸ f.property
  let g : cusp K τ := ⟨x, saturated hX hC hx'⟩
  have he : r • g = f := Subtype.ext hx
  rw [← he, map_smul, hann]

/-- For the cusp action it suffices to check compatibility on reductions
of integral cusp vectors. The full set of operator rows is retained. -/
theorem action_on_cusp {T : Type*} [CommRing T] [Module T S] (v : I → T)
    (hlift : Function.Surjective H.onCusp)
    (hact : ∀ i f, H.red (B i f.val) =
      H.obs (D.extend (incl (v i • H.onCusp f)))) :
    ∀ i s, D.op i (incl s) = D.extend (incl (v i • s)) := by
  intro i s
  obtain ⟨f,rfl⟩ := hlift s
  apply H.injective
  exact (H.actions i _ _ (H.compatible f)).symm.trans (hact i f)

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra R A] [Module T S]

/-- A realization on finite rows from integral constant-term cancellation
and the compatibility of reduction with one-step Hecke operations. -/
def realization (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (r : R)
    (hX : Function.Injective fun x : X => r • x)
    (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ f, H.red f = 0 → ∃ x, r • x = f)
    (hlift : Function.Surjective H.onCusp)
    (hann : ∀ s : S, r • s = 0)
    (hext : Function.Injective D.extend)
    (hs : ∀ f, D.sign (incl (H.onCusp f)) = 0)
    (hw : ∀ f, D.coeff (incl (H.onCusp f)) = w (H.onCusp f))
    (heig : ∀ i, D.eig i = χ (v i))
    (hact : ∀ i f, H.red (B i f.val) = H.obs (D.extend (incl (v i • H.onCusp f))))
    (h₂ : IsUnit (2:A)) (i j : I) (hu : IsUnit (D.eig i - D.eig j))
    (hτ : Function.Involutive τ) (hi : ∀ x, τ (B i x) = B i (τ x))
    (hj : ∀ x, τ (B j x) = B j (τ x)) (hk : ∀ x, K (B i x) = K (B j x)) :
    Realization D w χ v where
  incl := incl
  injective := H.incl_injective r hX hC hker hlift hann
  extended := hext
  sign := by
    intro s
    obtain ⟨f,rfl⟩ := hlift s
    exact hs f
  coeff := by
    intro s
    obtain ⟨f,rfl⟩ := hlift s
    exact hw f
  eigenvalues := heig
  action := H.action_on_cusp v hlift hact
  killer := ⟨i, j, hu, H.image h₂ i j hτ hi hj hk⟩

end Restriction
end BinaryHecke.Support
