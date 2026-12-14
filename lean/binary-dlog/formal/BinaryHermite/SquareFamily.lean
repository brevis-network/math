import BinaryHermite.Family
import BinaryHermite.SquareSolve

/-!
# Anti-rational table reduction with the cutoff 2q

The selected abscissae, point lift, field enumerations and the recovery
interface are identical for the two decoders. Only the retained modulus
and the smooth factorization enter the new arithmetic here.
-/

namespace BinaryHermite.SquareFamily

open BinaryLog BinaryKummer BinaryHecke
open BinaryHermite.Square (remaining)
open BinaryHermite.Family (positions shift_ne units units_spec points points_cover)

variable {n a q d : ℕ} {K E J I G : Type*} [Field K] [AddCommGroup E] [Field J]
  [DecidableEq K] {μ : Finset K} {A c : K} {mk : K → K → E}
  {recover : (K → K) → ℕ}

/-- Field and curve data, a list of positions and a power decoder suffice
to run the checked procedure. The mathematical witness for the true logs
is absent from this definition. -/
def run (s : Square n a q d) (D : Elliptic.Data q d E K)
    (μ : Finset K) (A c : K) (mk : K → K → E) (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (recover : (K → K) → ℕ) (log : E → ZMod (remaining n q))
    (x y : K) : Option (Option ℕ) :=
  s.run (positions q μ A c) D.alpha recover (Samples.sample A c mk ι labels) log zs x y

section Sound

variable [Fintype K] [CharP K 2] [Field G] [Fintype G]

/-- No hypothesis on the supplied log table or the implementation of
the coordinate constructor is needed for an accepted answer. -/
theorem run_correct (s : Square n a q d) (D : Elliptic.Data q d E K)
    (M : UnitsAt q μ) (A c : K) (mk : K → K → E) (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (log : E → ZMod (remaining n q)) (hK : Fintype.card K=q^d)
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
theorem sample_relative (s : Square n a q d) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (W : Projection K (q^d-1) (remaining n q))
    (log : E → ZMod (remaining n q)) (ht : Finish.Relative D W log) :
    ∃ t : ZMod (remaining n q), IsUnit t ∧ ∀ z ∈ positions q μ A c,
      log (Samples.sample A c mk ι labels z) = t * W.log (D.alpha+z) := by
  obtain ⟨t,hu,he⟩ := ht
  refine ⟨t,hu,fun z hz => ?_⟩
  have hq := Mask.power (show ∃ k, q=2^k from ⟨_,s.q_power⟩)
  obtain ⟨hv,hπ,hx⟩ := Samples.sample_spec D model hq s.N_even M hK hA hc hmk ι labels z hz
  rw [he _ hv hπ,hx]

/-- The projected sample vector is primitive on its own. -/
theorem primitive (s : Square n a q d) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q))
    (log : E → ZMod (remaining n q)) (ht : Finish.Relative D W log) :
    Presentation.Primitive (fun i : positions q μ A c =>
      log (Samples.sample A c mk ι labels i.val)) :=
  s.primitive hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht)

/-- The finite certificate succeeds for any relative table, before
either input element has been selected. -/
theorem verify_relative (s : Square n a q d) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q))
    (log : E → ZMod (remaining n q)) (ht : Finish.Relative D W log) :
    s.verify (positions q μ A c) D.alpha (Samples.sample A c mk ι labels) log zs = true :=
  s.verify_relative hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht) zs cover

variable [Field G] [Fintype G]

/-- A supplied table with one common scale suffices for all pairs in
every compatible input presentation. -/
theorem run_relative (s : Square n a q d) (D : Elliptic.Data q d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) (hmk : Finish.Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2))
    (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
    (W : Projection K (q^d-1) (remaining n q))
    (log : E → ZMod (remaining n q)) (ht : Finish.Relative D W log)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run s D μ A c mk ι labels zs recover log (f x) (f y) = some answer ∧
      Correct x y answer :=
  s.run_relative hrec (Samples.alpha_ne D s.q_pos) (shift_ne D M A c) hK W _ log
    (sample_relative s D model M hK hA hc hmk ι labels W log ht)
    zs cover hG f x y hx hy

end Complete

section Labelled

variable [Field I] [DecidableEq I]

/-- The complete computation, with both enumerations taken from the
labelled fields of cardinalities q and q². -/
def fromLabels (s : Square n a q d) (D : Elliptic.Data q d E K) (A c : K)
    (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2))
    (decode : List K → K → (K → K) → ℕ) (log : E → ZMod (remaining n q))
    (x y : K) : Option (Option ℕ) :=
  let zs := points e idx A c
  run s D (units e idx) A c mk ι labels zs (decode zs D.alpha⁻¹) log x y

variable [Fintype K] [CharP K 2] [Field G] [Fintype G]

theorem fromLabels_correct (s : Square n a q d) (D : Elliptic.Data q d E K)
    (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (decode : List K → K → (K → K) → ℕ)
    (hrec : Normalize.RecoverSpec (positions q (units e idx) A c) D.alpha⁻¹ (q^d-1)
      (decode (points e idx A c) D.alpha⁻¹))
    (log : E → ZMod (remaining n q)) (hK : Fintype.card K=q^d)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ)
    (ha : fromLabels s D A c mk e ι idx labels decode log (f x) (f y) = some answer) :
    Correct x y answer :=
  run_correct s D (units_spec e idx) A c mk ι labels _ (points_cover e idx A c)
    hrec log hK hG f x y hx hy answer ha

theorem fromLabels_relative [Fintype J] (s : Square n a q d)
    (D : Elliptic.Data q d E K) (model : Anti.Ordinary D A c)
    (hK : Fintype.card K=q^d) (hA : A^q=A) (hc : c^q=c)
    (hmk : Finish.Represents D A c mk) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (decode : List K → K → (K → K) → ℕ)
    (hrec : Normalize.RecoverSpec (positions q (units e idx) A c) D.alpha⁻¹ (q^d-1)
      (decode (points e idx A c) D.alpha⁻¹))
    (W : Projection K (q^d-1) (remaining n q))
    (log : E → ZMod (remaining n q)) (ht : Finish.Relative D W log)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, fromLabels s D A c mk e ι idx labels decode log (f x) (f y) = some answer ∧
      Correct x y answer :=
  run_relative s D model (units_spec e idx) hK hA hc hmk ι labels _
    (points_cover e idx A c) hrec W log ht hG f x y hx hy

end Labelled

end BinaryHermite.SquareFamily
