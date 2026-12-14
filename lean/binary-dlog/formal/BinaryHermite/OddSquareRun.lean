import BinaryHermite.OddSquareBridge
import BinaryHermite.SquareFamily

/-!
# Computing the relative logarithms with the circle matrix

The executable table uses the original circle rows. The square-modulus
comparison and the existence of a genuine relative solution enter only
the proof. When L=1 the table is identically zero and the matrix is
not solved.
-/

namespace BinaryCircle.Data

open BinaryHecke BinaryKummer BinaryLog BinaryHermite
open BinaryHermite.Square (remaining)
open BinaryHermite.Family (positions)

variable {T Γ X I E K : Type*} [AddCommGroup T] [AddCommGroup Γ] [Fintype X]
  [AddCommGroup E] [Field K] {n a q d L : ℕ} {D : Elliptic.Data q d E K}

/-- The normalized difference in the circle construction gives the
same paired readout used by the projected logarithm table. -/
theorem Solves.relative_of_difference {B : Data T Γ X I (ZMod L)}
    {v : T → ZMod L} {p : Bool → X → ZMod L} (hv : B.Solves v p)
    (φ : D.twist →+ T) (W : Projection K (q^d-1) L) (u : (ZMod L)ˣ)
    (he : ∀ z : D.twist, z ≠ 0 →
      2 * (u⁻¹).val * (v (φ z) - v 0) = W.log (D.alpha + D.x z.val)) :
    Bridge.Relative φ v (Bridge.target D W) := by
  refine ⟨u.val,u.isUnit,?_⟩
  intro z hz
  simp only [Residues.pairValue,Function.comp_apply,map_neg,map_zero,hv.even,Bridge.target]
  rw [← he z hz]
  calc
    _ = 2 * (v (φ z) - v 0) := by ring
    _ = _ := by rw [← mul_assoc,mul_left_comm,Units.mul_inv, mul_one]

variable [DecidableEq E]

omit [AddCommGroup T] in
/-- Extraction applies the scalar projection to both opposite points
and to the origin. -/
theorem extract_relative {φ : D.twist → T} {W : Projection K (q^d-1) L}
    {v : T → ZMod L} (ht : Bridge.Relative φ v (Bridge.target D W)) :
    Finish.Relative D W (Bridge.extract D φ v) := by
  obtain ⟨b,hb,he⟩ := ht
  refine ⟨b,hb,?_⟩
  intro z hz hπ
  rw [Bridge.extract,dif_pos hπ]
  exact he ⟨z,hπ⟩ (fun h₀ => hz (congrArg Subtype.val h₀))

variable [Fintype T] [DecidableEq T] [DecidableEq X]

/-- The table used by the algorithm. Only finite data and lists occur
in this definition. -/
def logs (B : Data T Γ X I (ZMod L)) (D : Elliptic.Data q d E K)
    (φ : D.twist → T) (ts : List T) (gs : List Γ) (xs : List X) (is : List I) :
    E → ZMod L :=
  if L = 1 then 0 else Bridge.extract D φ (B.solve ts gs xs is)

/-- The relative scaled logarithms on all nonzero anti-rational points.
The projection primitive condition can be obtained from any faithful
finite sample of those points. -/
theorem logs_of_primitive (B : Data T Γ X I (ZMod L)) (hL : 0 < L)
    (D : Elliptic.Data q d E K) (φ : D.twist → T) (W : Projection K (q^d-1) L)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I)
    (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hx : ∀ x, x ∈ xs) (hi : ∀ i, i ∈ is)
    (hcross : 1 < L → B.Crosses)
    (href : 1 < L → ∃ v p, B.Solves v p ∧ Bridge.Relative φ v (Bridge.target D W))
    (hp : ∀ v, Bridge.Relative φ v (Bridge.target D W) → Presentation.Primitive v) :
    Finish.Relative D W (B.logs D φ ts gs xs is) := by
  by_cases h : L = 1
  · have hs : Subsingleton (ZMod L) := by rw [h]; infer_instance
    exact ⟨1,isUnit_one,fun _ _ _ => Subsingleton.elim _ _⟩
  let _ : NeZero L := ⟨hL.ne'⟩
  have hl : 1 < L := by omega
  obtain ⟨v,p,hv,he⟩ := href hl
  obtain ⟨c,hc,hc'⟩ := B.solve_correct ts gs xs is ht hg hx hi v p hv (hp v he) (hcross hl)
  rw [logs,if_neg h]
  exact extract_relative (OddCertified.relative_scale he hc hc')

section Family

variable {J G : Type*} [Fintype K] [CharP K 2] [DecidableEq K] [Field J] [Fintype J]
  {μ : Finset K} {A c : K} {mk : K → K → E} {recover : (K → K) → ℕ}
  (B : Data T Γ X I (ZMod (remaining n q))) (s : Square n a q d)
  (D : Elliptic.Data q d E K) (model : Anti.Ordinary D A c)
  (M : UnitsAt q μ) (hK : Fintype.card K=q^d) (hA : A^q=A) (hc : c^q=c)
  (hmk : Finish.Represents D A c mk) (ι : J →+* K) (labels : J ≃ Fin (q^2))
  (hrec : Normalize.RecoverSpec (positions q μ A c) D.alpha⁻¹ (q^d-1) recover)
  (φ : D.twist → T) (W : Projection K (q^d-1) (remaining n q))
  (ts : List T) (gs : List Γ) (xs : List X) (is : List I)
  (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hx : ∀ x, x ∈ xs) (hi : ∀ i, i ∈ is)
  (hcross : 1 < remaining n q → B.Crosses)
  (href : 1 < remaining n q → ∃ v p, B.Solves v p ∧ Bridge.Relative φ v (Bridge.target D W))

include s model M hK hA hc hmk ι labels hrec ht hg hx hi hcross href

/-- Primitivity follows from the decoder and the finite anti-rational
sample. No primitivity hypothesis on a reference point is needed. -/
theorem logs_relative : Finish.Relative D W (B.logs D φ ts gs xs is) := by
  apply B.logs_of_primitive s.remaining_pos D φ W ts gs xs is ht hg hx hi hcross href
  intro v hv
  have hp := SquareFamily.primitive s D model M hK hA hc hmk ι labels hrec W
    (Bridge.extract D φ v) (extract_relative hv)
  apply OddVerify.extract_primitive (D:=D) (φ:=φ)
  intro r hr
  exact hp r fun i => hr (BinaryHermite.Samples.sample A c mk ι labels i.val)

variable [Field G] [Fintype G]

/-- End-to-end comparison with the checked solver using the selected
power decoder. Both the positive and negative answers are certified. -/
theorem square_run (zs : List K) (cover : ∀ z ∈ positions q μ A c, z ∈ zs)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx' : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, SquareFamily.run s D μ A c mk ι labels zs recover (B.logs D φ ts gs xs is)
      (f x) (f y) = some answer ∧ Correct x y answer :=
  SquareFamily.run_relative s D model M hK hA hc hmk ι labels zs cover hrec W _
    (B.logs_relative s D model M hK hA hc hmk ι labels hrec φ W ts gs xs is ht hg hx hi
      hcross href) hG f x y hx' hy

end Family

end BinaryCircle.Data
