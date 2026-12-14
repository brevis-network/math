import BinaryHecke.OldSelf
import BinaryHecke.Spectrum

/-!
# A common augmentation for the integral and characteristic-zero systems

The old character is determined by the action on the bounded integral
generators. Its trace formula at all places follows either from the old
vector at those places or from the corresponding characteristic-zero
spectral point.
-/

namespace BinaryHecke

open Parameters Cocycle Dihedral
open scoped BinaryHecke.Old.IntegralSystem

noncomputable section

variable {n a s q N C p e : ℕ} [Fact p.Prime]
  {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
  {P : Good n a s q N C} {he : 0 < e} {hd : p^e ∣ remaining n q C}

namespace Old.IntegralSystem

variable (A : IntegralSystem P he hd T)

/-- Canonical old character obtained from the bounded eigen-equations. -/
def augmentation : T →ₐ[ℤ_[p]] ℤ_[p] :=
  A.character.2.exists.choose

theorem augmentation_apply (i : A.I) : A.augmentation (A.v i) = A.values i :=
  A.character.2.exists.choose_spec.1 i

theorem certificate : Certificate P he hd A.augmentation :=
  ⟨A, A.augmentation_apply⟩

theorem eq_augmentation {aug : T →ₐ[ℤ_[p]] ℤ_[p]}
    (h : ∀ i, aug (A.v i) = A.values i) : aug = A.augmentation :=
  A.character_ext h A.augmentation_apply

theorem eigenvalue (t : T) : t • A.h = A.augmentation t • A.h := by
  have hv (i : A.I) : A.v i • A.h = A.augmentation (A.v i) • A.h := by
    rw [A.old, A.augmentation_apply]
  have hn : A.h ≠ 0 := fun hz => A.character.1.ne_zero (by rw [hz, map_zero])
  exact (A.integral.oldLine A.augmentation hv hn).1 t

theorem value_iff (t : T) (z : ℤ_[p]) :
    A.augmentation t = z ↔ t • A.h = z • A.h := by
  rw [A.eigenvalue]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h' := congrArg A.w h
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
  exact A.character.1.mul_right_cancel h'

/-- Agreement after change of coefficients need only be checked on
the bounded family. -/
theorem extend {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
    (ψ : T →ₐ[ℤ_[p]] S) (h : ∀ i, ψ (A.v i) = algebraMap ℤ_[p] S (A.values i)) :
    ψ = (Algebra.ofId ℤ_[p] S).comp A.augmentation := by
  apply AlgHom.ext_of_adjoin_eq_top A.integral.adjoin
  rintro _ ⟨i, rfl⟩
  rw [AlgHom.comp_apply, Algebra.ofId_apply, A.augmentation_apply, h]

end Old.IntegralSystem

namespace Bridge

variable [NeZero N] {G S I E Y J : Type*} [Group G] [TopologicalSpace G]
    [Field S] [Algebra ℤ_[p] S] [TopologicalSpace S]

/-- Characteristic-zero data before choosing an integral augmentation.
The spectral points separate the operator algebra. -/
structure GenericSpectrum (χ : PadicCharacter p e N s) (π : G →* DihedralGroup N)
    (v : I → T) (φ : E → I) (frob : E → G)
    (S Y J : Type*) [Field S] [Algebra ℤ_[p] S] [TopologicalSpace S] where
  unramified : IsLocallyConstant π
  eigen : Y → T →ₐ[ℤ_[p]] S
  separates : ∀ a b, (∀ y, eigen y a = eigen y b) → a = b
  rep : Y → G →* (M S)ˣ
  continuous : ∀ y, Continuous (rep y)
  determinant : ∀ y g, (rep y g).val.det =
    algebraMap ℤ_[p] S (χ.integral π g).val.det
  Fr : J → G
  dense : Dense {g | ∃ j, IsConj (Fr j) g}
  degree : J → ℕ
  operator : J → T
  generic : ∀ y j, eigen y (operator j) =
    algebraMap ℤ_[p] S (((s : ℤ_[p])^4)^degree j) * (rep y (Fr j)).val.trace
  index : I → J
  finite : ∀ i, v i = operator (index i)
  rational : ∀ x, degree (index (φ x)) = 1 ∧ IsConj (Fr (index (φ x))) (frob x)

namespace GenericSpectrum

variable {π : G →* DihedralGroup N} {v : I → T} {φ : E → I} {frob : E → G}
    (H : GenericSpectrum (PadicCharacter.lift P he hd) π v φ frob S Y J)
    (A : Old.IntegralSystem P he hd T)

def oldValue (j : J) : ℤ_[p] :=
  ((s:ℤ_[p])^4)^H.degree j * ((PadicCharacter.lift P he hd).integral π (H.Fr j)).val.trace

/-- Supply the old-point identities after the integral character has
been derived. -/
def specialize (aug : T →ₐ[ℤ_[p]] ℤ_[p])
    (h : ∀ j, aug (H.operator j) = H.oldValue j) :
    Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y J where
  unramified := H.unramified
  eigen := H.eigen
  separates := H.separates
  rep := H.rep
  continuous := H.continuous
  determinant := H.determinant
  Fr := H.Fr
  dense := H.dense
  degree := H.degree
  operator := H.operator
  generic := H.generic
  old := h
  index := H.index
  finite := H.finite
  rational := H.rational

/-- In the first construction all good-place operators act on the
same integral old vector with the dihedral Frobenius values. -/
def of_action (h : ∀ j, H.operator j • A.h = H.oldValue j • A.h) :
    Spectrum (PadicCharacter.lift P he hd) π A.augmentation v φ frob S Y J :=
  H.specialize A.augmentation fun j => (A.value_iff _ _).mpr (h j)

/-- The generic point is dihedral at the good Frobenius classes.
This only involves the characteristic-zero representations. -/
def OldPoint (y : Y) : Prop :=
  ∀ j, (H.rep y (H.Fr j)).val.trace = algebraMap ℤ_[p] S
    ((PadicCharacter.lift P he hd).integral π (H.Fr j)).val.trace

theorem point_value {y : Y} (hy : H.OldPoint y) (j : J) :
    H.eigen y (H.operator j) = algebraMap ℤ_[p] S (H.oldValue j) := by
  rw [H.generic, hy, oldValue, map_mul]

include H A in
/-- Scalar injectivity follows from separation together with the
integral augmentation. No additional faithfulness assumption on S is
necessary. -/
theorem scalar_injective : Function.Injective (algebraMap ℤ_[p] S) := by
  intro x y hxy
  have h := H.separates (algebraMap ℤ_[p] T x) (algebraMap ℤ_[p] T y)
    (fun z => by rw [(H.eigen z).commutes, (H.eigen z).commutes, hxy])
  simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using congrArg A.augmentation h

/-- When the old spectral point is known, matching the bounded integral
eigenvalues suffices for the trace identities on all good places. -/
theorem from_point
    {y : Y} (hy : H.OldPoint y)
    (hb : ∀ i, H.eigen y (A.v i) = algebraMap ℤ_[p] S (A.values i)) :
    ∀ j, A.augmentation (H.operator j) = H.oldValue j := by
  intro j
  apply H.scalar_injective A
  rw [← H.point_value hy, A.extend _ hb, AlgHom.comp_apply, Algebra.ofId_apply]

def of_point
    {y : Y} (hy : H.OldPoint y)
    (hb : ∀ i, H.eigen y (A.v i) = algebraMap ℤ_[p] S (A.values i)) :
    Spectrum (PadicCharacter.lift P he hd) π A.augmentation v φ frob S Y J :=
  H.specialize A.augmentation (H.from_point A hy hb)

/-- Bounded operators may be indexed by distinct finite types.
Only their identification inside the same Hecke algebra is needed. -/
theorem bounded {y : Y} (hy : H.OldPoint y)
    (b : A.I → I) (hv : ∀ i, A.v i = v (b i))
    (hw : ∀ i, A.values i = H.oldValue (H.index (b i))) :
    ∀ i, H.eigen y (A.v i) = algebraMap ℤ_[p] S (A.values i) := by
  intro i
  rw [hv, H.finite, H.point_value hy, hw]

theorem unique_augmentation (hold : ∀ j, A.augmentation (H.operator j) = H.oldValue j) :
    ∃! aug : T →ₐ[ℤ_[p]] ℤ_[p], (∀ i, aug (A.v i) = A.values i) ∧
      Old.Certificate P he hd aug ∧
      Nonempty (Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y J) := by
  exact ⟨A.augmentation, ⟨A.augmentation_apply, A.certificate,
    ⟨H.specialize A.augmentation hold⟩⟩, fun _ h => A.eq_augmentation h.1⟩

/-- Recover the full spectrum from a dihedral spectral point and its
bounded eigenvalues, with the same augmentation as in A.certificate. -/
def of_dihedral {y : Y} (hy : H.OldPoint y)
    (b : A.I → I) (hv : ∀ i, A.v i = v (b i))
    (hw : ∀ i, A.values i = H.oldValue (H.index (b i))) :
    Spectrum (PadicCharacter.lift P he hd) π A.augmentation v φ frob S Y J :=
  H.of_point A hy (H.bounded A hy b hv hw)

theorem joint {y : Y} (hy : H.OldPoint y)
    (b : A.I → I) (hv : ∀ i, A.v i = v (b i))
    (hw : ∀ i, A.values i = H.oldValue (H.index (b i))) :
    ∃! aug : T →ₐ[ℤ_[p]] ℤ_[p], (∀ i, aug (A.v i) = A.values i) ∧
      Old.Certificate P he hd aug ∧
      Nonempty (Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y J) :=
  H.unique_augmentation A (H.from_point A hy (H.bounded A hy b hv hw))

theorem joint_of_action (h : ∀ j, H.operator j • A.h = H.oldValue j • A.h) :
    ∃! aug : T →ₐ[ℤ_[p]] ℤ_[p], (∀ i, aug (A.v i) = A.values i) ∧
      Old.Certificate P he hd aug ∧
      Nonempty (Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y J) :=
  H.unique_augmentation A fun j => (A.value_iff _ _).mpr (h j)

end GenericSpectrum
end Bridge
end
end BinaryHecke
