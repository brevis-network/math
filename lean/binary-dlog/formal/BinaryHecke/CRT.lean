import BinaryHecke.CRTBasic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Free rank-one solutions over a composite modulus

A matrix and its right-hand side reduce entry by entry at each prime power.
The homogeneous kernel is free of rank one over the composite ring if its
local kernels are free of rank one. Every generator has unit coordinates
in any family of local bases. The index set of prime factors is used only
in the proof, not for finding a generator of the composite system.
-/

noncomputable section

namespace BinaryHecke.CRT

variable {L : ℕ}

section Module

variable {S : Type*} [AddCommGroup S] [Module (ZMod L) S]

/-- A generator of the cyclic module. -/
def Generates (L : ℕ) {S : Type*} [AddCommGroup S] [Module (ZMod L) S] (x : S) : Prop :=
  ∀ y : S, ∃ a : ZMod L, a • x = y

theorem generates_iff (e : S ≃ₗ[ZMod L] ZMod L) (x : S) :
    Generates L x ↔ IsUnit (e x) := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := hx (e.symm 1)
    have h := congrArg e ha
    rw [e.map_smul, smul_eq_mul, e.apply_symm_apply] at h
    exact IsUnit.of_mul_eq_one_right a h
  · intro h y
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h
    refine ⟨e y * b, e.injective ?_⟩
    rw [e.map_smul, smul_eq_mul, mul_assoc, hb, mul_one]

theorem exists_generator (h : Nonempty (S ≃ₗ[ZMod L] ZMod L)) :
    ∃ x : S, Generates L x := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm 1, (generates_iff e _).mpr (by rw [e.apply_symm_apply]; exact isUnit_one)⟩

variable {Sp : L.primeFactors → Type*} [∀ p, AddCommGroup (Sp p)]
  [∀ p, Module (ZMod (modN p)) (Sp p)]

/-- The localization map and its scalar compatibility. -/
structure Decomposition (L : ℕ) (S : Type*) [AddCommGroup S] [Module (ZMod L) S]
    (Sp : L.primeFactors → Type*) [∀ p, AddCommGroup (Sp p)]
    [∀ p, Module (ZMod (modN p)) (Sp p)] where
  loc : S ≃+ ∀ p, Sp p
  scalar : ∀ (a : ZMod L) (x : S) (p : L.primeFactors), loc (a • x) p = red p a • loc x p

namespace Decomposition

variable [NeZero L] (D : Decomposition L S Sp)
  (E : ∀ p : L.primeFactors, Sp p ≃ₗ[ZMod (modN p)] ZMod (modN p))

/-- Combine the local coordinates into a free rank-one coordinate. -/
def assemble : S ≃ₗ[ZMod L] ZMod L :=
  (D.loc.trans ((AddEquiv.piCongrRight fun p => (E p).toAddEquiv).trans
    (ZMod.equivPi L (NeZero.ne L)).symm.toAddEquiv)).toLinearEquiv (by
      intro a x
      change glue (fun p => E p (D.loc (a • x) p)) = a * glue (fun p => E p (D.loc x p))
      apply CRT.ext
      intro p
      rw [red_glue, D.scalar, (E p).map_smul, smul_eq_mul, map_mul, red_glue])

@[simp]
theorem assemble_red (x : S) (p : L.primeFactors) :
    red p (D.assemble E x) = E p (D.loc x p) :=
  red_glue (fun p => E p (D.loc x p)) p

include D in
theorem rank_one (h : ∀ p : L.primeFactors,
    Nonempty (Sp p ≃ₗ[ZMod (modN p)] ZMod (modN p))) :
    Nonempty (S ≃ₗ[ZMod L] ZMod L) :=
  ⟨D.assemble fun p => Classical.choice (h p)⟩

/-- The generator selected over the composite ring has a unit local
coordinate. No choice of the global generator is prescribed. -/
theorem local_unit {x : S} (hx : Generates L x) (p : L.primeFactors) :
    IsUnit (E p (D.loc x p)) := by
  rw [← D.assemble_red E x p]
  exact ((generates_iff (D.assemble E) x).mp hx).map (red p)

theorem local_unit_multiple {x : S} (hx : Generates L x) (p : L.primeFactors) :
    ∃ u : ZMod (modN p), IsUnit u ∧ D.loc x p = u • (E p).symm 1 := by
  refine ⟨_, D.local_unit E hx p, (E p).injective ?_⟩
  rw [(E p).map_smul, smul_eq_mul, (E p).apply_symm_apply, mul_one]

theorem local_nonzero {x : S} (hx : Generates L x) (p : L.primeFactors) :
    residue p (E p (D.loc x p)) ≠ 0 :=
  (unit_iff p _).mp (D.local_unit E hx p)

end Decomposition

end Module


section Matrix

open Matrix

variable {I J : Type*} [Fintype I]

abbrev solution {R : Type*} [CommRing R] (A : Matrix J I R) :=
  LinearMap.ker A.mulVecLin

abbrev localMatrix (A : Matrix J I (ZMod L)) (p : L.primeFactors) : Matrix J I (ZMod (modN p)) :=
  A.map (red p)

/-- Pointwise reduction of an arbitrary column vector. -/
def reduceVec {ι : Type*} (p : L.primeFactors) (x : ι → ZMod L) :
    ι → ZMod (modN p) := fun i => red p (x i)

theorem reduce_mulVec (A : Matrix J I (ZMod L)) (p : L.primeFactors) (x : I → ZMod L) :
    reduceVec p (A *ᵥ x) = localMatrix A p *ᵥ reduceVec p x := by
  funext j
  simp only [mulVec, dotProduct, reduceVec, localMatrix, map_apply, map_sum, map_mul]

theorem reduce_solution (A : Matrix J I (ZMod L)) (p : L.primeFactors) (x : solution A) :
    reduceVec p x.val ∈ solution (localMatrix A p) := by
  have hx : A *ᵥ x.val = 0 := x.property
  change localMatrix A p *ᵥ reduceVec p x.val = 0
  rw [← reduce_mulVec, hx]
  funext i
  simp [reduceVec]

/-- A solution at modulus L determines a family of solutions at every
exact prime power dividing L. -/
def reduceMap (A : Matrix J I (ZMod L)) :
    solution A →+ ∀ p : L.primeFactors, solution (localMatrix A p) where
  toFun x p := ⟨reduceVec p x.val, reduce_solution A p x⟩
  map_zero' := by
    funext p
    apply Subtype.ext
    funext i
    exact map_zero (red p)
  map_add' x y := by
    funext p
    apply Subtype.ext
    funext i
    exact map_add (red p) (x.val i) (y.val i)

@[simp]
theorem reduceMap_apply (A : Matrix J I (ZMod L)) (x : solution A)
    (p : L.primeFactors) (i : I) :
    (reduceMap A x p).val i = red p (x.val i) := rfl

variable [NeZero L]

theorem vec_ext {ι : Type*} {x y : ι → ZMod L}
    (h : ∀ p : L.primeFactors, reduceVec p x = reduceVec p y) : x = y := by
  funext i
  exact CRT.ext fun p => congrFun (h p) i

theorem reduceMap_bijective (A : Matrix J I (ZMod L)) :
    Function.Bijective (reduceMap A) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact vec_ext fun p => congrArg Subtype.val (congrFun h p)
  · intro v
    let x (i : I) := glue (fun p => (v p).val i)
    have hc (p : L.primeFactors) : reduceVec p x = (v p).val := by
      funext i
      exact red_glue (fun p => (v p).val i) p
    have hx : x ∈ solution A := by
      change A *ᵥ x = 0
      apply vec_ext
      intro p
      rw [reduce_mulVec, hc, show localMatrix A p *ᵥ (v p).val = 0 from (v p).property]
      funext i
      exact (map_zero (red p)).symm
    refine ⟨⟨x,hx⟩, ?_⟩
    funext p
    exact Subtype.ext (hc p)

/-- The composite solution space is the product of the local kernels. -/
def matrixDecomposition (A : Matrix J I (ZMod L)) :
    Decomposition L (solution A) (fun p => solution (localMatrix A p)) where
  loc := AddEquiv.ofBijective (reduceMap A) (reduceMap_bijective A)
  scalar := by
    intro a x p
    apply Subtype.ext
    funext i
    exact map_mul (red p) a (x.val i)

@[simp]
theorem matrixDecomposition_loc (A : Matrix J I (ZMod L))
    (x : solution A) (p : L.primeFactors) :
    (matrixDecomposition A).loc x p = reduceMap A x p := rfl

theorem matrix_rank_one (A : Matrix J I (ZMod L))
    (h : ∀ p : L.primeFactors,
      Nonempty (solution (localMatrix A p) ≃ₗ[ZMod (modN p)] ZMod (modN p))) :
    Nonempty (solution A ≃ₗ[ZMod L] ZMod L) :=
  (matrixDecomposition A).rank_one h


/-- Local uniqueness of the normalized eigensystem gives global uniqueness
by pointwise gluing. Rows may include the normalization equation. -/
theorem unique_solution (A : Matrix J I (ZMod L)) (b : J → ZMod L)
    (h : ∀ p : L.primeFactors, ∃! v : I → ZMod (modN p),
      localMatrix A p *ᵥ v = reduceVec p b) :
    ∃! x : I → ZMod L, A *ᵥ x = b := by
  unfold ExistsUnique at h
  choose v hv huniq using h
  let x (i : I) := glue (fun p => v p i)
  have hx (p : L.primeFactors) : reduceVec p x = v p := by
    funext i
    exact red_glue (fun p => v p i) p
  refine ⟨x, vec_ext fun p => ?_, ?_⟩
  · rw [reduce_mulVec, hx, hv]
  · intro y hy
    apply vec_ext
    intro p
    rw [hx]
    apply huniq
    rw [← reduce_mulVec, hy]

/-- A proposed global generator reduces to a unit multiple of any
specified local basis vector. -/
theorem matrix_local_generator (A : Matrix J I (ZMod L))
    (x : solution A) (hx : Generates L x)
    (E : ∀ p : L.primeFactors,
      solution (localMatrix A p) ≃ₗ[ZMod (modN p)] ZMod (modN p))
    (p : L.primeFactors) :
    ∃ u : ZMod (modN p), residue p u ≠ 0 ∧
      ∀ i, red p (x.val i) = u * ((E p).symm 1).val i := by
  obtain ⟨u,hu,h⟩ := (matrixDecomposition A).local_unit_multiple E hx p
  refine ⟨u, (unit_iff p _).mp hu, fun i => ?_⟩
  exact congrFun (congrArg Subtype.val h) i

/-- Local comparison with an unknown logarithm table is sufficient,
provided each local comparison has nonzero inertia at the residue field. -/
theorem generator_proportional {ι : Type*} (A : Matrix J I (ZMod L))
    (x : solution A) (hx : Generates L x)
    (E : ∀ p : L.primeFactors,
      solution (localMatrix A p) ≃ₗ[ZMod (modN p)] ZMod (modN p))
    (T : Matrix ι I (ZMod L)) (y : ι → ZMod L)
    (h : ∀ p : L.primeFactors, ∃ c : ZMod (modN p), residue p c ≠ 0 ∧
      ∀ i, (localMatrix T p *ᵥ ((E p).symm 1).val) i = c * red p (y i)) :
    ∃ v : ZMod L, IsUnit v ∧ ∀ i, (T *ᵥ x.val) i = v * y i := by
  apply glue_proportional
  intro p
  obtain ⟨c, hc, hc'⟩ := h p
  obtain ⟨u, hu, hu'⟩ := matrix_local_generator A x hx E p
  have hun : IsUnit (u*c) := ((unit_iff p u).mpr hu).mul ((unit_iff p c).mpr hc)
  refine ⟨u*c, (unit_iff p _).mp hun, fun i => ?_⟩
  have he : reduceVec p x.val = u • ((E p).symm 1).val := funext hu'
  change reduceVec p (T *ᵥ x.val) i = _
  rw [reduce_mulVec, he, Matrix.mulVec_smul, Pi.smul_apply, hc' i, smul_eq_mul, mul_assoc]

end Matrix

end BinaryHecke.CRT
