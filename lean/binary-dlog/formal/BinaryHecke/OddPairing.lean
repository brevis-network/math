import BinaryHecke.CRTBasic
import BinaryKummer.Presentation
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Ring

/-!
# The odd-operator pairing

The odd operators kill the old vector. Pairing two errors and subtracting
the same expression with the operator indices interchanged isolates one
two-by-two minor multiplied by the norm of the old vector. The two errors
supply two factors of the modulus while the norm removes exactly one.
Only the projected scalar columns need a primitivity certificate.
-/

namespace BinaryHecke.OddPairing

variable {R S A I : Type*} [CommRing R] [AddCommGroup S] [Module R S] [CommRing A]

/-- All two-by-two minors of a pair of scalar columns vanish. -/
def Cross (x y : I → A) : Prop := ∀ i j, x i * y j = x j * y i

/-- Conditions on the old vector and the odd operators. Symmetry and
nondegeneracy of the form are unnecessary. -/
structure Hyp (B : LinearMap.BilinForm R S) (T : I → Module.End R S) (h : S) (m : R) : Prop where
  adj : ∀ i x y, B (T i x) y = B x (T i y)
  comm : ∀ i j x, T i (T j x) = T j (T i x)
  kill : ∀ i, T i h = 0
  ne : m ≠ 0
  norm : ∃ u : R, IsUnit u ∧ B h h = m * u

/-- Each individual error is divisible in the integral vector space. -/
def Approx (T : I → Module.End R S) (h : S) (m : R) (g : S) (d : I → R) : Prop :=
  ∀ i, ∃ r : S, T i g - d i • h = m • r

/-- A proposed scalar column arising by reduction of an integral solution. -/
def Lifted (T : I → Module.End R S) (h : S) (m : R) (ρ : R →+* A) (x : I → A) : Prop :=
  ∃ (g : S) (d : I → R), Approx T h m g d ∧ ∀ i, ρ (d i) = x i

section Integral

variable {B : LinearMap.BilinForm R S} {T : I → Module.End R S}
  {h g g' : S} {m : R} {d d' : I → R}

theorem approx_of_eq (r : I → S) (he : ∀ i, T i g = d i • h + m • r i) :
    Approx T h m g d :=
  fun i => ⟨r i, by rw [he, add_sub_cancel_left]⟩

private theorem expand_error (a b : S) (x y : R) (ha : B a h = 0) (hb : B h b = 0) :
    B (a - x • h) (b - y • h) = B a b + x*y*B h h := by
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ha, hb]
  ring

/-- The mixed-pairing identity also works directly on the rectangular
row images `a` and `b`. No extension of these maps to the ambient space
is required. -/
theorem minor_identity (a b : I → S) (d d' : I → R)
    (ha : ∀ i, B (a i) h = 0) (hb : ∀ i, B h (b i) = 0)
    (hc : ∀ i j, B (a i) (b j) = B (a j) (b i)) (i j : I) :
    B (a i - d i • h) (b j - d' j • h) - B (a j - d j • h) (b i - d' i • h) =
      (d i * d' j - d j * d' i) * B h h := by
  rw [expand_error _ _ _ _ (ha i) (hb j), expand_error _ _ _ _ (ha j) (hb i), hc i j]
  ring

variable [IsDomain R]

/-- One power of the modulus remains after cancellation of the old norm. -/
theorem minor_dvd_of_mixed (a b : I → S)
    (ha : ∀ i, B (a i) h = 0) (hb : ∀ i, B h (b i) = 0)
    (hc : ∀ i j, B (a i) (b j) = B (a j) (b i))
    (hm : m ≠ 0) (hn : ∃ u : R, IsUnit u ∧ B h h = m * u)
    (he : ∀ i, ∃ r : S, a i - d i • h = m • r)
    (he' : ∀ i, ∃ r : S, b i - d' i • h = m • r) (i j : I) :
    m ∣ d i * d' j - d j * d' i := by
  have hh (k l : I) : m*m ∣ B (a k - d k • h) (b l - d' l • h) := by
    obtain ⟨r, hr⟩ := he k
    obtain ⟨s, hs⟩ := he' l
    simp only [hr, hs, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨B r s, by ring⟩
  obtain ⟨u, hu, hu'⟩ := hn
  have hd := dvd_sub (hh i j) (hh j i)
  rw [minor_identity a b d d' ha hb hc, hu', ← mul_assoc,
    hu.dvd_mul_right, mul_comm (d i * d' j - d j * d' i) m] at hd
  exact (mul_dvd_mul_iff_left hm).mp hd

theorem Hyp.minor_dvd (H : Hyp B T h m) (hg : Approx T h m g d)
    (hg' : Approx T h m g' d') (i j : I) : m ∣ d i * d' j - d j * d' i := by
  apply minor_dvd_of_mixed (B := B) (h := h) (fun k => T k g) (fun k => T k g')
    _ _ _ H.ne H.norm hg hg' i j
  · intro k
    rw [H.adj, H.kill, map_zero]
  · intro k
    rw [← H.adj, H.kill, map_zero, LinearMap.zero_apply]
  · intro k l
    rw [H.adj, H.comm, ← H.adj]

omit [IsDomain R] in
theorem cross_of_dvd (ρ : R →+* A) (hρ : ρ m = 0)
    (hd : ∀ i j, m ∣ d i * d' j - d j * d' i) :
    Cross (ρ ∘ d) (ρ ∘ d') := by
  intro i j
  have hz := map_dvd ρ (hd i j)
  rw [hρ, zero_dvd_iff, map_sub, map_mul, map_mul, sub_eq_zero] at hz
  exact hz

/-- Reduction is valid in any coefficient ring killing the modulus. -/
theorem Hyp.cross (H : Hyp B T h m) (ρ : R →+* A) (hρ : ρ m = 0)
    (hg : Approx T h m g d) (hg' : Approx T h m g' d') :
    Cross (ρ ∘ d) (ρ ∘ d') :=
  cross_of_dvd ρ hρ (H.minor_dvd hg hg')

theorem Hyp.cross_of_lifts (H : Hyp B T h m) (ρ : R →+* A) (hρ : ρ m = 0)
    {x y : I → A} (hx : Lifted T h m ρ x) (hy : Lifted T h m ρ y) : Cross x y := by
  obtain ⟨g, d, hg, hd⟩ := hx
  obtain ⟨g', d', hg', hd'⟩ := hy
  intro i j
  rw [← hd i, ← hd j, ← hd' i, ← hd' j]
  exact H.cross ρ hρ hg hg' i j

end Integral

section Certificates

variable {x y : I → A}

/-- A linear readout equal to one on the reference column fixes the
proportionality scalar of every candidate. -/
theorem proportional_readout (hc : Cross x y) {l : (I → A) →ₗ[A] A} (hl : l x = 1)
    (i : I) : y i = l y * x i := by
  have hv : y i • x = x i • y := by
    funext j
    change y i * x j = x i * y j
    rw [mul_comm, hc j i]
  have hs := congrArg l hv
  rw [map_smul, map_smul, hl, smul_eq_mul, smul_eq_mul, mul_one, mul_comm (x i)] at hs
  exact hs

/-- A second successful readout makes the proportionality scalar a unit. -/
theorem unit_multiple_readout (hc : Cross x y) {l l' : (I → A) →ₗ[A] A}
    (hl : l x = 1) (hl' : l' y = 1) :
    ∃ a : A, IsUnit a ∧ ∀ i, y i = a * x i := by
  have he := proportional_readout hc hl
  refine ⟨l y, IsUnit.of_mul_eq_one (l' x) ?_, he⟩
  have hv : y = l y • x := funext he
  rw [← smul_eq_mul, ← map_smul, ← hv, hl']

variable [Fintype I]

/-- A row used to certify primitivity of the scalar projection. -/
def readout (w : I → A) : (I → A) →ₗ[A] A where
  toFun z := w ⬝ᵥ z
  map_add' := fun _ _ => dotProduct_add _ _ _
  map_smul' := fun _ _ => dotProduct_smul _ _ _

theorem proportional (hc : Cross x y) {w : I → A} (hw : w ⬝ᵥ x = 1) :
    ∀ i, y i = (w ⬝ᵥ y) * x i :=
  proportional_readout hc (l := readout w) hw

theorem unit_multiple (hc : Cross x y) {w w' : I → A}
    (hw : w ⬝ᵥ x = 1) (hw' : w' ⬝ᵥ y = 1) :
    ∃ a : A, IsUnit a ∧ ∀ i, y i = a * x i :=
  unit_multiple_readout hc (l := readout w) (l' := readout w') hw hw'

/-- A fixed primitive true solution suffices even when no primitivity
condition is imposed on the candidate. -/
theorem unique_multiple (hc : Cross x y) {w : I → A} (hw : w ⬝ᵥ x = 1) :
    ∃! a : A, ∀ i, y i = a * x i := by
  refine ⟨w ⬝ᵥ y, proportional hc hw, fun a ha => ?_⟩
  have hv : y = a • x := funext ha
  rw [hv, dotProduct_smul, hw, smul_eq_mul, mul_one]

omit [Fintype I] in
/-- Only sampled linear combinations of the scalar columns need be
primitive. The two verifying maps can even use different samples. -/
theorem unit_multiple_sample {J K : Type*} [Fintype J] [Fintype K] (hc : Cross x y)
    (P : (I → A) →ₗ[A] (J → A)) (Q : (I → A) →ₗ[A] (K → A))
    {w : J → A} {w' : K → A} (hw : w ⬝ᵥ P x = 1) (hw' : w' ⬝ᵥ Q y = 1) :
    ∃ a : A, IsUnit a ∧ ∀ i, y i = a * x i :=
  unit_multiple_readout hc (l := (readout w).comp P) (l' := (readout w').comp Q) hw hw'

end Certificates

section Composite

open BinaryKummer.Presentation

variable {L : ℕ} [NeZero L] {x y : I → ZMod L}

theorem crt_cross
    (h : ∀ p : L.primeFactors, Cross (CRT.red p ∘ x) (CRT.red p ∘ y)) : Cross x y := by
  intro i j
  apply CRT.ext
  intro p
  rw [map_mul, map_mul]
  exact h p i j

theorem crt_glue
    (h : ∀ p : L.primeFactors, ∃ a : ZMod (CRT.modN p), IsUnit a ∧
      ∀ i, CRT.red p (y i) = a * CRT.red p (x i)) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ i, y i = a * x i := by
  apply CRT.glue_proportional
  intro p
  obtain ⟨a, ha, he⟩ := h p
  exact ⟨a, (CRT.unit_iff p a).mp ha, he⟩

variable [Fintype I]

theorem primitive_certificate (hx : Primitive x) : ∃ w : I → ZMod L, w ⬝ᵥ x = 1 :=
  (primitive_iff_surjective x).mp hx 1

theorem multiple_of_primitive (hc : Cross x y) (hx : Primitive x) :
    ∃! a : ZMod L, ∀ i, y i = a * x i := by
  obtain ⟨w, hw⟩ := primitive_certificate hx
  exact unique_multiple hc hw

theorem unit_of_primitive (hc : Cross x y) (hx : Primitive x) (hy : Primitive y) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ i, y i = a * x i := by
  obtain ⟨w, hw⟩ := primitive_certificate hx
  obtain ⟨w', hw'⟩ := primitive_certificate hy
  exact unit_multiple hc hw hw'

theorem crt_unit_multiple
    (h : ∀ p : L.primeFactors, Cross (CRT.red p ∘ x) (CRT.red p ∘ y))
    {w w' : I → ZMod L} (hw : w ⬝ᵥ x = 1) (hw' : w' ⬝ᵥ y = 1) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ i, y i = a * x i :=
  unit_multiple (crt_cross h) hw hw'

/-- The solver only certifies its own scalar columns. A primitive
reference table need not be supplied to the algorithm. -/
theorem crt_verified
    (h : ∀ p : L.primeFactors, Cross (CRT.red p ∘ x) (CRT.red p ∘ y))
    (hx : Primitive x) {w : I → ZMod L} (hw : w ⬝ᵥ y = 1) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ i, y i = a * x i := by
  obtain ⟨v, hv⟩ := primitive_certificate hx
  exact crt_unit_multiple h hv hw

end Composite

end BinaryHecke.OddPairing
