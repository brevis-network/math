import BinaryKummer.Tensor
import BinaryKummer.LiftBasic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# The one-extra-digit rank argument for the circle relations

An actual solution at precision e and an arbitrary solution over the
residue field lift to exact sign eigenvectors one digit higher. Products
of their residuals vanish. The tensor identity then forces the residue
vectors to have vanishing two-by-two minors.
-/

namespace BinaryKummer.Tensor

open Matrix Lift

variable {F U : Type*} [Field F] [Fintype F] [DecidableEq F]
  [CommGroup U] [Fintype U] [DecidableEq U]

section Project

variable {R S : Type*} [CommRing R] [CommRing S]

theorem J_action (x : U → R) (i : U) : (J U R *ᵥ x) i = x (i⁻¹) := by
  simp [J, Matrix.mulVec, dotProduct, ite_mul]

theorem J_map_action (φ : R →+* S) (x : U → S) (i : U) :
    ((J U R).map φ *ᵥ x) i = x (i⁻¹) := by
  have e : (J U R).map φ = J U S := by
    ext a b
    simp [J, apply_ite φ]
  rw [e, J_action]

/-- Lift a residue vector and project with (1 + εJ)/2. -/
theorem lift_parity {ε : R} (he : ε^2 = 1) (h2 : IsUnit (2:R))
    (φ : R →+* S) (hs : Function.Surjective φ)
    (p : U → S) (hp : (J U R).map φ *ᵥ p = φ ε • p) :
    ∃ x : U → R, φ ∘ x = p ∧ J U R *ᵥ x = ε • x := by
  obtain ⟨b, hb⟩ := h2.exists_left_inv
  let z : U → R := fun i => (hs (p i)).choose
  have hz (i : U) : φ (z i) = p i := (hs (p i)).choose_spec
  refine ⟨fun i => b * (z i + ε * z (i⁻¹)), ?_, ?_⟩
  · funext i
    have hp' : p (i⁻¹) = φ ε * p i := by
      rw [← J_map_action φ p i, hp]
      rfl
    change φ (b * (z i + ε * z (i⁻¹))) = p i
    rw [map_mul, map_add, map_mul, hz, hz, hp', ← mul_assoc (φ ε), ← map_mul,
        ← pow_two, he, map_one, one_mul, ← two_mul, ← mul_assoc, ← map_ofNat φ 2,
        ← map_mul, hb, map_one, one_mul]
  · funext i
    rw [J_action, inv_inv, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b * z (i⁻¹)) * he

omit [CommGroup U] in
theorem residual_zero (φ : R →+* S) {x : U → R} {p : U → S} (hx : φ ∘ x = p)
    {A : Matrix U U R} {b : R} (hp : A.map φ *ᵥ p = φ b • p) (i : U) :
    φ ((residual A b *ᵥ x) i) = 0 := by
  subst p
  rw [residual, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, map_sub, RingHom.map_mulVec, hp, Pi.smul_apply,
      smul_eq_mul, map_mul]
  exact sub_self _

end Project

variable {ℓ e q d : ℕ} [Fact ℓ.Prime] {g c : Fˣ}
variable {P N : Matrix U U (O ℓ e)} {T : Fˣ → Matrix U U (O ℓ e)}
variable {p : U → ZMod (ℓ^e)} {a : U → ZMod ℓ}

/-- Reduction of a vector already given to precision e. -/
abbrev toPrime (ℓ e : ℕ) (he : 0 < e) : ZMod (ℓ^e) →+* ZMod ℓ :=
  ZMod.castHom (dvd_pow_self ℓ he.ne') (ZMod ℓ)

omit [CommGroup U] in
private theorem vanishes {x y : U → O ℓ e} (hx : red ℓ e ∘ x = p)
    (hy : modPrime ℓ e ∘ y = a) (i j : U) {A B : Matrix U U (O ℓ e)} {s t : O ℓ e}
    (hAx : A.map (red ℓ e) *ᵥ p = red ℓ e s • p)
    (hAy : A.map (modPrime ℓ e) *ᵥ a = modPrime ℓ e s • a)
    (hBx : B.map (red ℓ e) *ᵥ p = red ℓ e t • p)
    (hBy : B.map (modPrime ℓ e) *ᵥ a = modPrime ℓ e t • a) :
    pair x y i j (residual A s) (residual B t) = 0 := by
  rw [pair, redPrime_mul (residual_zero _ hx hAx i) (residual_zero _ hy hBy j),
    mul_comm, redPrime_mul (residual_zero _ hx hBx j) (residual_zero _ hy hAy i), sub_zero]

/-- The residue of the precision-e vector and every mod-prime competitor
have vanishing two-by-two minors. No pivot is needed for this identity. -/
theorem Hyp.cross (D : Lift.Data ℓ e q d g c) (h : Hyp P N T q c D.χ)
    (he : 0 < e)
    (hp : Solution P N T q c D.χ D.h D.ε (red ℓ e) p)
    (ha : Solution P N T q c D.χ D.h D.ε (modPrime ℓ e) a)
    (i j : U) :
    toPrime ℓ e he (p i) * a j = a i * toPrime ℓ e he (p j) := by
  obtain ⟨x,hx,hxp⟩ :=
    lift_parity D.sign_sq D.unit_two _ (red_surjective ℓ e) p hp.parity
  obtain ⟨y,hy,hyp⟩ :=
    lift_parity D.sign_sq D.unit_two _ (modPrime_surjective ℓ e) a ha.parity
  have hid := h.residual_identity D.sum_sq D.sign_sq (show D.h = _ from rfl) hxp hyp i j
  have hxy : ((q : O ℓ e) - D.ε * D.h ^ 2) * (x i * y j - y i * x j) = 0 := by
    apply D.unit_factor.mul_right_eq_zero.mp
    rw [← mul_assoc, ← hid, vanishes hx hy i j hp.left ha.left hp.right ha.right,
      vanishes hx hy i j hp.right ha.right hp.left ha.left, add_zero, mul_zero, add_zero]
    exact Finset.sum_eq_zero (fun t _ =>
      vanishes hx hy i j (hp.circles t) (ha.circles t) (hp.circles t) (ha.circles t))
  have hx' (u : U) : modPrime ℓ e (x u) = toPrime ℓ e he (p u) := by
    rw [← modPrime_of_red he, ← hx]
    rfl
  have hy' (u : U) : modPrime ℓ e (y u) = a u := congrFun hy u
  have h0 := (D.valuation _).mp hxy
  rw [map_sub, map_mul, map_mul, hx', hy', hy', hx', sub_eq_zero] at h0
  exact h0

/-- A nonzero residue certifies that every solution modulo the prime is
proportional to the true vector. -/
theorem Hyp.proportional (D : Lift.Data ℓ e q d g c) (h : Hyp P N T q c D.χ)
    (he : 0 < e)
    (hp : Solution P N T q c D.χ D.h D.ε (red ℓ e) p)
    (ha : Solution P N T q c D.χ D.h D.ε (modPrime ℓ e) a)
    (hne : ∃ i, toPrime ℓ e he (p i) ≠ 0) :
    ∃ b : ZMod ℓ, a = b • (toPrime ℓ e he ∘ p) := by
  obtain ⟨i, hi⟩ := hne
  refine ⟨a i / toPrime ℓ e he (p i), ?_⟩
  funext j
  apply mul_left_cancel₀ hi
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← mul_assoc,
    mul_div_cancel₀ _ hi]
  exact h.cross D he hp ha i j

section Space

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

/-- The common kernel of the linear equations at the chosen precision. -/
def space (P N : Matrix U U R) (T : Fˣ → Matrix U U R)
    (q : ℕ) (c : Fˣ) (χ : F →*₀ R) (h ε : R)
    (φ : R →+* S) : Submodule S (U → S) where
  carrier := {x | Solution P N T q c χ h ε φ x}
  zero_mem' := by
    constructor <;> simp
  add_mem' := by
    intro x y hx hy
    constructor
    · rw [mulVec_add, hx.parity, hy.parity, smul_add]
    · rw [mulVec_add, hx.left, hy.left, smul_add]
    · rw [mulVec_add, hx.right, hy.right, smul_add]
    · intro t
      rw [mulVec_add, hx.circles, hy.circles, smul_add]
  smul_mem' := by
    intro b x hx
    constructor
    · rw [mulVec_smul, hx.parity, smul_comm]
    · rw [mulVec_smul, hx.left, smul_comm]
    · rw [mulVec_smul, hx.right, smul_comm]
    · intro t
      rw [mulVec_smul, hx.circles, smul_comm]

omit [CommGroup U] [DecidableEq U] in
private theorem map_eigen {A : Matrix U U R} {v : U → S} {φ : R →+* S}
    {ψ : R →+* K} (τ : S →+* K) (hτ : ∀ x, τ (φ x) = ψ x)
    {b : R} (h : A.map φ *ᵥ v = φ b • v) :
    A.map ψ *ᵥ (τ ∘ v) = ψ b • (τ ∘ v) := by
  have hm : (A.map φ).map τ = A.map ψ := by ext i j; exact hτ _
  funext i
  rw [← hm, ← τ.map_mulVec, h, Pi.smul_apply, smul_eq_mul, map_mul, hτ]
  rfl

omit [Fintype F] in
/-- Base change of an eigenvector along compatible coefficient maps. -/
theorem Solution.baseChange {P N : Matrix U U R} {T : Fˣ → Matrix U U R}
    {χ : F →*₀ R} {h ε : R} {x : U → S} {φ : R →+* S} {ψ : R →+* K}
    (hx : Solution P N T q c χ h ε φ x) (τ : S →+* K) (hτ : ∀ y, τ (φ y) = ψ y) :
    Solution P N T q c χ h ε ψ (τ ∘ x) :=
  ⟨map_eigen τ hτ hx.parity, map_eigen τ hτ hx.left,
    map_eigen τ hτ hx.right, fun t => map_eigen τ hτ (hx.circles t)⟩

end Space

/-- The residue-field kernel is precisely the line generated by the
reduction of a solution at precision e with a unit coordinate. -/
theorem Hyp.space_eq (D : Lift.Data ℓ e q d g c) (h : Hyp P N T q c D.χ)
    (he : 0 < e)
    (hp : Solution P N T q c D.χ D.h D.ε (red ℓ e) p)
    (hne : ∃ i, toPrime ℓ e he (p i) ≠ 0) :
    space P N T q c D.χ D.h D.ε (modPrime ℓ e) =
      Submodule.span (ZMod ℓ) {toPrime ℓ e he ∘ p} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨b,hb⟩ := h.proportional D he hp hy hne
    exact Submodule.mem_span_singleton.mpr ⟨b, hb.symm⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact hp.baseChange (toPrime ℓ e he) (modPrime_of_red he)

/-- Exact nullity one, with no condition that a prescribed coordinate is nonzero. -/
theorem Hyp.finrank_eq_one (D : Lift.Data ℓ e q d g c) (h : Hyp P N T q c D.χ)
    (he : 0 < e)
    (hp : Solution P N T q c D.χ D.h D.ε (red ℓ e) p)
    (hne : ∃ i, toPrime ℓ e he (p i) ≠ 0) :
    Module.finrank (ZMod ℓ) ↥(space P N T q c D.χ D.h D.ε (modPrime ℓ e)) = 1 := by
  rw [h.space_eq D he hp hne]
  apply finrank_span_singleton
  intro hz
  obtain ⟨i, hi⟩ := hne
  exact hi (congrFun hz i)

end BinaryKummer.Tensor
