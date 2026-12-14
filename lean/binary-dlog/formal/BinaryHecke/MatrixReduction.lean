import BinaryHecke.LinearSolve
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exact reduction of the two matrix systems

Let `m ∣ L`. A solution of the reduced homogeneous equations can be
lifted entrywise and multiplied by `L / m` to obtain an actual solution
modulo `L`. A Bézout row reads off its scalar, after which one cancels
`L / m` by returning to the smaller modulus. In particular the residual
ranks required for elimination follow directly from the composite
solution and certificate. This works for non-coprime factors as well.
-/

namespace BinaryHecke

open Matrix

namespace MatrixReduction

variable {L m : ℕ} {I J : Type*}

/-- Entrywise coefficient reduction to a divisor of the modulus. -/
abbrev red (h : m ∣ L) : ZMod L →+* ZMod m := ZMod.castHom h (ZMod m)

theorem lift_vec (h : m ∣ L) (x : I → ZMod m) :
    ∃ z : I → ZMod L, red h ∘ z = x := by
  choose z hz using fun i => ZMod.castHom_surjective h (x i)
  exact ⟨z, funext hz⟩

variable [NeZero L]

theorem scaled_zero_iff (h : m ∣ L) (z : ZMod L) :
    ((L / m : ℕ) : ZMod L) * z = 0 ↔ red h z = 0 := by
  have hd : 0 < L / m :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) h) (Nat.pos_of_dvd_of_pos h (NeZero.pos L))
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, map_natCast,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← Nat.div_mul_cancel h]
  exact Nat.mul_dvd_mul_iff_left hd

theorem scaled_eq_iff (h : m ∣ L) (x y : ZMod L) :
    ((L / m : ℕ) : ZMod L) * x = ((L / m : ℕ) : ZMod L) * y ↔ red h x = red h y := by
  rw [← sub_eq_zero, ← mul_sub, scaled_zero_iff, map_sub, sub_eq_zero]

theorem scaled_vec_iff (h : m ∣ L) (x y : I → ZMod L) :
    ((L / m : ℕ) : ZMod L) • x = ((L / m : ℕ) : ZMod L) • y ↔ red h ∘ x = red h ∘ y := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun i => scaled_eq_iff h (x i) (y i)

variable [Fintype I] (M : Matrix J I (ZMod L)) (h : m ∣ L)

/-- Pull a reduced solution back to the full kernel by scaling a lift. -/
theorem scaled_kernel_iff (v : I → ZMod L) :
    ((L / m : ℕ) : ZMod L) • v ∈ CRT.solution M ↔
      red h ∘ v ∈ CRT.solution (M.map (red h)) := by
  change M *ᵥ (((L / m : ℕ) : ZMod L) • v) = 0 ↔ M.map (red h) *ᵥ (red h ∘ v) = 0
  rw [mulVec_smul, funext_iff, funext_iff]
  refine forall_congr' fun j => ?_
  change ((L / m : ℕ) : ZMod L) * (M *ᵥ v) j = 0 ↔
    (M.map (red h) *ᵥ (red h ∘ v)) j = 0
  rw [scaled_zero_iff, RingHom.map_mulVec]

/-- Injective matrix maps between free modules over `ZMod L` remain
injective under every reduction modulo a divisor. -/
theorem injective (hi : Function.Injective M.mulVecLin) :
    Function.Injective (M.map (red h)).mulVecLin := by
  intro x y he
  obtain ⟨a, rfl⟩ := lift_vec h x
  obtain ⟨b, rfl⟩ := lift_vec h y
  apply (scaled_vec_iff h a b).mp
  apply hi
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_smul, scaled_vec_iff]
  funext j
  rw [Function.comp_apply, Function.comp_apply, RingHom.map_mulVec, RingHom.map_mulVec]
  exact congrFun he j

omit [NeZero L] in
theorem injective_of_unique (b : J → ZMod L) (hu : ∃! x : I → ZMod L, M *ᵥ x = b) :
    Function.Injective M.mulVecLin := by
  obtain ⟨f, hf, huniq⟩ := hu
  intro x y hxy
  have h : f + (x - y) = f := by
    apply huniq
    rw [mulVec_add, mulVec_sub, hf, show M *ᵥ x = M *ᵥ y from hxy, sub_self, add_zero]
  exact sub_eq_zero.mp (add_left_cancel (h.trans (add_zero f).symm))

theorem unique_solution (b : J → ZMod L) (hu : ∃! x : I → ZMod L, M *ᵥ x = b) :
    ∃! y : I → ZMod m, M.map (red h) *ᵥ y = red h ∘ b := by
  have hi := injective M h (injective_of_unique M b hu)
  obtain ⟨f, hf⟩ := hu.exists
  have hz : M.map (red h) *ᵥ (red h ∘ f) = red h ∘ b := by
    rw [← hf]
    exact funext fun j => ((red h).map_mulVec M f j).symm
  exact ⟨_, hz, fun y hy => hi (hy.trans hz.symm)⟩

variable (x : CRT.solution M) (hx : CRT.Generates L x)
  (w : I → ZMod L) (hw : w ⬝ᵥ x.val = 1)

omit [NeZero L] in
/-- The given global generator supplies a solution of the smaller matrix. -/
def reduced : CRT.solution (M.map (red h)) := by
  refine ⟨red h ∘ x.val, ?_⟩
  change M.map (red h) *ᵥ (red h ∘ x.val) = 0
  funext j
  rw [← RingHom.map_mulVec, show M *ᵥ x.val = 0 from x.property]
  exact map_zero _

include hx hw

/-- Every local solution is recovered from one scalar, computed by
the very same Bézout row after reduction. -/
theorem scalar_formula (y : I → ZMod m) (hy : y ∈ CRT.solution (M.map (red h))) :
    ((red h ∘ w) ⬝ᵥ y) • (red h ∘ x.val) = y := by
  obtain ⟨z, rfl⟩ := lift_vec h y
  obtain ⟨a, ha⟩ := hx ⟨_, (scaled_kernel_iff M h z).mpr hy⟩
  have he : a • x.val = ((L / m : ℕ) : ZMod L) • z := congrArg Subtype.val ha
  have ha' : a = ((L / m : ℕ) : ZMod L) * (w ⬝ᵥ z) := by
    have ht := congrArg (fun t => w ⬝ᵥ t) he
    simpa only [dotProduct_smul, smul_eq_mul, hw, mul_one] using ht
  rw [← RingHom.map_dotProduct]
  funext i
  change red h (w ⬝ᵥ z) * red h (x.val i) = red h (z i)
  rw [← map_mul, ← scaled_eq_iff, ← mul_assoc, ← ha']
  exact congrFun he i

theorem generates : CRT.Generates m (reduced M h x) :=
  fun y => ⟨_, Subtype.ext (scalar_formula M h x hx w hw y.val y.property)⟩

/-- The local basis is the image of the global generator itself. -/
theorem free :
    ∃ e : CRT.solution (M.map (red h)) ≃ₗ[ZMod m] ZMod m, e (reduced M h x) = 1 := by
  let l : CRT.solution (M.map (red h)) →ₗ[ZMod m] ZMod m :=
    { toFun := fun y => (red h ∘ w) ⬝ᵥ y.val
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have h₁ : l (reduced M h x) = 1 := by
    change (red h ∘ w) ⬝ᵥ (red h ∘ x.val) = 1
    rw [← RingHom.map_dotProduct, hw, map_one]
  have h₂ (y : CRT.solution (M.map (red h))) : l y • reduced M h x = y :=
    Subtype.ext (scalar_formula M h x hx w hw y.val y.property)
  have hb : Function.Bijective l := by
    constructor
    · intro y z he
      exact (h₂ y).symm.trans ((congrArg (· • reduced M h x) he).trans (h₂ z))
    · intro a
      exact ⟨a • reduced M h x, by rw [map_smul, h₁, smul_eq_mul, mul_one]⟩
  exact ⟨LinearEquiv.ofBijective l hb, h₁⟩

theorem residual_corank [Fact m.Prime] :
    (M.map (red h)).rank + 1 = Fintype.card I := by
  obtain ⟨e, _⟩ := free M h x hx w hw
  have hk : Module.finrank (ZMod m) (CRT.solution (M.map (red h))) = 1 :=
    e.finrank_eq.trans (Module.finrank_self _)
  rw [← hk, Matrix.rank, CRT.solution, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

end MatrixReduction

namespace Sparse.System

open MatrixReduction

variable {L m : ℕ} [NeZero L] {F X Y I : Type*} [Fintype F] [Fintype I] [DecidableEq I]
  (D : System (ZMod L) F X Y I) (hl : ∀ p : L.primeFactors, (D.map (CRT.red p)).LocalInputs)

include hl in
omit [Fintype I] [DecidableEq I] in
/-- The normalized solution remains unique at arbitrary lower precision. -/
theorem normalized_mod (h : m ∣ L) :
    ∃! x, Support.Normalized (D.map (red h)).frame x := by
  have hb : red h ∘ rhs (ZMod L) X Y I = rhs (ZMod m) X Y I := by
    funext r
    cases r with
    | none => exact map_one _
    | some => exact map_zero _
  have hu := MatrixReduction.unique_solution D.main h _ (D.unique_solution (fun p => (hl p).1))
  rw [D.map_main, hb] at hu
  simpa only [normalized_iff] using hu

variable {D} {r : Output L F I} (hr : D.Correct r)

include hr

/-- The same solution, with all scalar entries reduced, is a basis of
the tangent directions at every lower precision. -/
theorem Correct.direction_mod (h : m ∣ L) :
    ∃ y : Support.directions (D.map (red h)).frame (red h ∘ r.1),
      (∀ c, y.val.1 c = red h (r.2.1 (.inl c))) ∧
      (∀ i, y.val.2 i = red h (r.2.1 (.inr i))) ∧
      ∃ e : Support.directions (D.map (red h)).frame (red h ∘ r.1) ≃ₗ[ZMod m] ZMod m,
        e y = 1 := by
  let E : CRT.solution ((D.tangent r.1).map (red h)) ≃ₗ[ZMod m]
      Support.directions (D.map (red h)).frame (red h ∘ r.1) :=
    (LinearEquiv.ofEq _ _ (congrArg (fun M => CRT.solution M) (D.map_tangent (red h) r.1))).trans
      ((D.map (red h)).tangentEquiv (red h ∘ r.1))
  obtain ⟨e, he⟩ :=
    MatrixReduction.free _ h hr.generator hr.generates r.2.2 hr.bezout
  refine ⟨E (MatrixReduction.reduced _ h hr.generator), fun _ => rfl, fun _ => rfl,
    E.symm.trans e, ?_⟩
  rw [LinearEquiv.trans_apply, E.symm_apply_apply, he]

include hl

/-- Exact column ranks over every residue field, as required for a
unit-pivot elimination of either system. -/
theorem Correct.residual_ranks (h : m ∣ L) [Fact m.Prime] :
    (D.map (red h)).main.rank = Fintype.card F ∧
    ((D.map (red h)).tangent (red h ∘ r.1)).rank + 1 = Fintype.card F + Fintype.card I := by
  rw [← D.map_main, ← D.map_tangent, ← Fintype.card_sum]
  constructor
  · have hi := MatrixReduction.injective_of_unique D.main _
      (D.unique_solution (fun p => (hl p).1))
    exact (LinearMap.finrank_range_of_inj (MatrixReduction.injective _ h hi)).trans
      (Module.finrank_pi _)
  · exact MatrixReduction.residual_corank _ h hr.generator hr.generates r.2.2 hr.bezout

/-- All assertions about the finite systems descend to every divisor of
the original modulus, including every intermediate prime power. -/
theorem Correct.local_inputs_mod (h : m ∣ L) : (D.map (red h)).LocalInputs := by
  have hn := D.normalized_mod hl h
  have he : Support.Normalized (D.map (red h)).frame (red h ∘ r.1) := by
    rw [← normalized_iff, ← D.map_main]
    funext t
    rw [← RingHom.map_mulVec, hr.eigen]
    cases t with
    | none => exact map_one _
    | some => exact map_zero _
  refine ⟨hn, fun x hx => ?_⟩
  rw [hn.unique hx he]
  obtain ⟨_, _, _, e, _⟩ := hr.direction_mod h
  exact ⟨e⟩

end Sparse.System

end BinaryHecke
