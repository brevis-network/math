import BinaryKummer.TensorBasic

/-!
# Explicit simultaneous-eigenvector equations as rows

The single row family below is defined over any commutative coefficient ring.
Reducing its coefficients along a ring homomorphism produces the same family
as building it over the target ring. In particular it works for the original
composite modulus as well as the reductions used in the rank proof.
-/

namespace BinaryKummer

variable {F K U R S : Type*} [Field F] [Field K] [CommGroup U]
  [CommRing R] [CommRing S] {q : ℕ}

section Maps

theorem map_J (U : Type*) [CommGroup U] [DecidableEq U] (φ : R →+* S) :
    (J U R).map φ = J U S := by
  ext i a
  simp [J, apply_ite φ]

theorem map_P (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (φ : R →+* S) :
    (P A c χ).map φ = P A c (φ.toMonoidWithZeroHom.comp χ) := by
  ext
  rfl

theorem map_N (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (φ : R →+* S) :
    (N A c χ).map φ = N A c (φ.toMonoidWithZeroHom.comp χ) := by
  ext
  rfl

theorem map_μ (χ : F →*₀ R) (h ε : R) (φ : R →+* S) (t : Fˣ) :
    φ (μ χ h ε t) = μ (φ.toMonoidWithZeroHom.comp χ) (φ h) (φ ε) t := by
  simp [μ]

variable [Fintype F] [DecidableEq F]

theorem map_H (χ : F →*₀ R) (φ : R →+* S) (z : F) :
    φ (H χ z) = H (φ.toMonoidWithZeroHom.comp χ) z := by
  simp [H, apply_ite φ]

theorem map_T (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (φ : R →+* S) (t : Fˣ) :
    (T A c χ t).map φ = T A c (φ.toMonoidWithZeroHom.comp χ) t := by
  ext i a
  exact map_H χ φ _

theorem map_M [DecidableEq U] (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R)
    (φ : R →+* S) (t : Fˣ) :
    (M (T A c χ) q c t).map φ = M (T A c (φ.toMonoidWithZeroHom.comp χ)) q c t := by
  unfold M
  rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), map_T]
  ext i a
  split_ifs <;> simp [Matrix.map_apply, Matrix.one_apply, J, apply_ite φ]

end Maps

/-- The four sets of rows correspond to inversion, the two character
matrices, and the circle matrices indexed by the nonzero scalars. -/
abbrev Row (F U : Type*) [Field F] := U ⊕ U ⊕ U ⊕ (Fˣ × U)

section Equations

open Matrix

variable [DecidableEq U]

private def residual (B : Matrix U U R) (r : R) : Matrix U U R :=
  B - r • (1 : Matrix U U R)

omit [CommGroup U] in
private theorem map_residual (B : Matrix U U R) (r : R) (φ : R →+* S) :
    (residual B r).map φ = residual (B.map φ) (φ r) := by
  ext i a
  simp [residual, Matrix.one_apply, apply_ite φ]

omit [CommGroup U] in
private theorem residual_iff [Fintype U] (B : Matrix U U R) (r : R)
    (φ : R →+* S) (x : U → S) :
    B.map φ *ᵥ x = φ r • x ↔ ∀ i, ∑ a, φ (residual B r i a) * x a = 0 := by
  have h : (residual B r).map φ *ᵥ x = B.map φ *ᵥ x - φ r • x := by
    rw [map_residual, residual, sub_mulVec, smul_mulVec, one_mulVec]
  rw [← sub_eq_zero, ← h, funext_iff]
  rfl

variable [Fintype F] [DecidableEq F]

/-- The relation matrix over the original coefficient ring. -/
def system (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (h ε : R) :
    Row F U → U → R
  | .inl i => residual (J U R) ε i
  | .inr (.inl i) => residual (P A c χ) h i
  | .inr (.inr (.inl i)) => residual (N A c χ) (ε * h) i
  | .inr (.inr (.inr (t,i))) =>
      residual (M (T A c χ) q c t) (μ χ h ε t) i

/-- Evaluation of each row commutes with change of coefficients. -/
theorem map_system (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (h ε : R)
    (φ : R →+* S) (r : Row F U) (i : U) :
    φ (system A c χ h ε r i) =
      system A c (φ.toMonoidWithZeroHom.comp χ) (φ h) (φ ε) r i := by
  rcases r with j | j | j | ⟨t,j⟩
  · simp only [system, ← Matrix.map_apply (f := φ), map_residual, map_J]
  · simp only [system, ← Matrix.map_apply (f := φ), map_residual, map_P]
  · simp only [system, ← Matrix.map_apply (f := φ), map_residual, map_N, map_mul]
  · simp only [system, ← Matrix.map_apply (f := φ), map_residual, map_M, map_μ]

/-- Solving the displayed homogeneous system is equivalent to satisfying
all of the simultaneous-eigenvector identities used by the tensor argument. -/
theorem system_iff [Fintype U] (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R)
    (h ε : R) (φ : R →+* S) (x : U → S) :
    Tensor.Solution (P A c χ) (N A c χ) (T A c χ) q c χ h ε φ x ↔
      ∀ r, ∑ i, φ (system A c χ h ε r i) * x i = 0 := by
  constructor
  · intro hs r
    rcases r with i | i | i | ⟨t,i⟩
    · exact (residual_iff _ _ _ _).mp hs.parity i
    · exact (residual_iff _ _ _ _).mp hs.left i
    · exact (residual_iff _ _ _ _).mp hs.right i
    · exact (residual_iff _ _ _ _).mp (hs.circles t) i
  · intro hs
    exact ⟨(residual_iff _ _ _ _).mpr (fun i => hs (.inl i)),
      (residual_iff _ _ _ _).mpr (fun i => hs (.inr (.inl i))),
      (residual_iff _ _ _ _).mpr (fun i => hs (.inr (.inr (.inl i)))),
      fun t => (residual_iff _ _ _ _).mpr (fun i => hs (.inr (.inr (.inr (t,i)))))⟩

end Equations

end BinaryKummer

