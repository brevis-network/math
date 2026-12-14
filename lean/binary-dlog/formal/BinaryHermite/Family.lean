import BinaryHermite.Anti
import BinaryHermite.ScalarSolve

/-!
# Two square-field decoders with one anti-rational interface

The only decoder-specific input to the proof is recovery of a common
power up to an unknown multiplicative constant. The sample selector and
the projected logarithm checks are shared. A rejected table gives none,
a proof of nonmembership gives some none, and a logarithm gives some
of its least nonnegative value.
-/

namespace BinaryHermite.Family

open BinaryLog BinaryKummer BinaryHecke
open BinaryHecke.Parameters (remaining)

variable {n a q d C : ℕ} {K E J I G : Type*} [Field K] [AddCommGroup E] [Field J]
  [DecidableEq K] {μ : Finset K} {A c : K} {mk : K → K → E}
  {recover : (K → K) → ℕ}

/-- The base-field sample positions for this curve. -/
abbrev positions (q : ℕ) (μ : Finset K) (A c : K) :=
  Mask.omega q μ (Orbit.tr q.log2 A) c

/-- Field and curve data, a list of positions and a power decoder suffice
to run the checked procedure. The mathematical witness for the true logs
is absent from this definition. -/
def run (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (μ : Finset K) (A c : K) (mk : K → K → E) (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (recover : (K → K) → ℕ) (log : E → ZMod (remaining n q C))
    (x y : K) : Option (Option ℕ) :=
  s.run (positions q μ A c) D.alpha recover (Samples.sample A c mk ι labels) log zs x y

theorem shift_ne [CharP K 2] (D : Elliptic.Data q d E K) (M : UnitsAt q μ) (A c : K) :
    ∀ z ∈ positions q μ A c, D.alpha + z ≠ 0 :=
  fun z hz => D.alpha_shift_ne (M.fixed z (Finset.mem_filter.mp hz).1)

section Sound

variable [Fintype K] [CharP K 2] [Field G] [Fintype G]

/-- No hypothesis on the supplied log table or the implementation of
the coordinate constructor is needed for an accepted answer. -/
theorem run_correct (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (M : UnitsAt q μ) (A c : K) (mk : K → K → E) (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (log : E → ZMod (remaining n q C)) (hK : Fintype.card K=q^d)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ)
    (ha : run s D μ A c mk ι labels zs recover log (f x) (f y) = some answer) :
    Correct x y answer :=
  s.run_correct hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK
    _ log zs cover hG f x y hx hy answer ha

end Sound

section Complete

variable [Fintype K] [CharP K 2] [Fintype J]

/-- The same unknown unit applies to every selected abscissa. -/
theorem sample_relative (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (W : Projection K (q^d-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (ht : Finish.Relative D W log) :
    ∃ t : ZMod (remaining n q C), IsUnit t ∧ ∀ z ∈ positions q μ A c,
      log (Samples.sample A c mk ι labels z) = t * W.log (D.alpha+z) := by
  obtain ⟨t,hu,he⟩ := ht
  refine ⟨t,hu,fun z hz => ?_⟩
  have hq := Mask.power (show ∃ k, q=2^k from ⟨_,s.q_power⟩)
  obtain ⟨hv,hπ,hx⟩ := Samples.sample_spec D model hq s.N_even M hK hA hc hmk ι labels z hz
  rw [he _ hv hπ,hx]

/-- The projected sample vector is primitive on its own. -/
theorem primitive (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (ht : Finish.Relative D W log) :
    Presentation.Primitive (fun i : positions q μ A c =>
      log (Samples.sample A c mk ι labels i.val)) :=
  s.primitive hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht)

/-- The finite certificate succeeds for any relative table, before
either input element has been selected. -/
theorem verify_relative (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (ht : Finish.Relative D W log) :
    s.verify (positions q μ A c) D.alpha (Samples.sample A c mk ι labels) log zs = true :=
  s.verify_relative hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht) zs cover

variable [Field G] [Fintype G]

/-- A supplied table with one common scale suffices for all pairs in
every compatible input presentation. -/
theorem run_relative (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (ht : Finish.Relative D W log)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run s D μ A c mk ι labels zs recover log (f x) (f y) = some answer ∧
      Correct x y answer :=
  s.run_relative hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht)
    zs cover hG f x y hx hy

end Complete

section Labelled

variable [Field I] [DecidableEq I]

/-- Enumerate nonzero base elements by their labels. -/
def units (e : I →+* K) (idx : I ≃ Fin q) : Finset K :=
  ((Search.elements idx).toFinset.erase 0).image e

theorem units_spec (e : I →+* K) (idx : I ≃ Fin q) : UnitsAt q (units e idx) := by
  let _ := Fintype.ofEquiv (Fin q) idx.symm
  have hc : Fintype.card I = q := (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have he : (Search.elements idx).toFinset = Finset.univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨idx i,List.mem_finRange _,idx.symm_apply_apply _⟩))
      (Finset.mem_univ _)
  rw [units,he]
  exact unitsAt_image e hc

def points (e : I →+* K) (idx : I ≃ Fin q) (A c : K) : List K :=
  ((Search.elements idx).map e).filter fun z =>
    decide (z ∈ positions q (units e idx) A c)

theorem points_iff (e : I →+* K) (idx : I ≃ Fin q) (A c : K) (z : K) :
    z ∈ points e idx A c ↔ z ∈ positions q (units e idx) A c := by
  rw [points,List.mem_filter,decide_eq_true_eq]
  refine and_iff_right_of_imp fun h => ?_
  have hz := (Finset.mem_filter.mp h).1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp (Finset.mem_erase.mp hi).2,rfl⟩

theorem points_cover (e : I →+* K) (idx : I ≃ Fin q) (A c : K) :
    ∀ z ∈ positions q (units e idx) A c, z ∈ points e idx A c :=
  fun z => (points_iff e idx A c z).mpr

theorem points_length (e : I →+* K) (idx : I ≃ Fin q) (A c : K) :
    (points e idx A c).length ≤ q := by
  unfold points
  exact (List.length_filter_le _ _).trans_eq (by rw [List.length_map,Search.length_elements])

/-- The complete computation, with both enumerations taken from the
labelled fields of cardinalities q and q². -/
def fromLabels (s : Scalars n a q d C) (D : Elliptic.Data q d E K) (A c : K)
    (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2))
    (decode : List K → K → (K → K) → ℕ) (log : E → ZMod (remaining n q C))
    (x y : K) : Option (Option ℕ) :=
  let zs := points e idx A c
  run s D (units e idx) A c mk ι labels zs (decode zs D.alpha⁻¹) log x y

variable [Fintype K] [CharP K 2] [Field G] [Fintype G]

theorem fromLabels_correct (s : Scalars n a q d C) (D : Elliptic.Data q d E K)
    (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (decode : List K → K → (K → K) → ℕ)
    (hrec : Normalize.RecoverSpec (positions q (units e idx) A c) D.alpha⁻¹ (q^d-1)
      (decode (points e idx A c) D.alpha⁻¹))
    (log : E → ZMod (remaining n q C)) (hK : Fintype.card K=q^d)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ)
    (ha : fromLabels s D A c mk e ι idx labels decode log (f x) (f y) = some answer) :
    Correct x y answer :=
  run_correct s D (units_spec e idx) A c mk ι labels _ (points_cover e idx A c)
    hrec log hK hG f x y hx hy answer ha

theorem fromLabels_relative [Fintype J] (s : Scalars n a q d C)
    (D : Elliptic.Data q d E K) (model : Anti.Ordinary D A c)
    (hK : Fintype.card K=q^d) (hA : A^q=A) (hc : c^q=c)
    (hmk : Finish.Represents D A c mk) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (decode : List K → K → (K → K) → ℕ)
    (hrec : Normalize.RecoverSpec (positions q (units e idx) A c) D.alpha⁻¹ (q^d-1)
      (decode (points e idx A c) D.alpha⁻¹))
    (W : Projection K (q^d-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (ht : Finish.Relative D W log)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, fromLabels s D A c mk e ι idx labels decode log (f x) (f y) = some answer ∧
      Correct x y answer :=
  run_relative s D model (units_spec e idx) hK hA hc hmk ι labels _
    (points_cover e idx A c) hrec W log ht hG f x y hx hy

end Labelled

end BinaryHermite.Family
