import BinaryPT.Field
import BinaryPT.Container
import BinaryCircle.PlaneExtract

/-!
# The four coefficients of a plane through three points

For each of the three points, two projective jets supply all coefficients
through order two. Equality tests choose the rows, including the successive
coefficients at a repeated point. Each minor has fixed size.
-/

namespace BinaryPT.Plane

open BinaryCircle.Plane

variable {I : Type} {X : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)]

/-- Exactly the three orders used in the finite plane computation. -/
structure JetData (X : I → Tree) (u : ∀ i, Jet (K i)) : Prop where
  value : P X (fun i => (u i).value)
  first : P X (fun i => (u i).first)
  second : P X (fun i => (u i).second)

private def RowData (X : I → Tree) (r : ∀ i, Row (K i)) : Prop :=
  ∀ j, P X (fun i => r i j)

private theorem row_segre (hK : PField X K)
    {u v : ∀ i, K i × K i} (hu : P X u) (hv : P X v) :
    RowData X (fun i => segre (u i) (v i)) := by
  intro j
  fin_cases j
  · exact hK.mul hu.fst hv.fst
  · exact hK.mul hu.fst hv.snd
  · exact hK.mul hu.snd hv.fst
  · exact hK.mul hu.snd hv.snd

private theorem row_add (hK : PField X K) {r s : ∀ i, Row (K i)}
    (hr : RowData X r) (hs : RowData X s) :
    RowData X (fun i => r i + s i) :=
  fun j => hK.add (hr j) (hs j)

private theorem jet_rows (hK : PField X K) {u v : ∀ i, Jet (K i)}
    (hu : JetData X u) (hv : JetData X v) :
    RowData X (fun i => (u i).row (v i) 0) ∧
    RowData X (fun i => (u i).row (v i) 1) ∧
    RowData X (fun i => (u i).row (v i) 2) :=
  ⟨row_segre hK hu.value hv.value,
   row_add hK (row_segre hK hu.first hv.value) (row_segre hK hu.value hv.first),
   row_add hK (row_add hK (row_segre hK hu.second hv.value)
     (row_segre hK hu.first hv.first)) (row_segre hK hu.value hv.second)⟩

private theorem minor (hK : PField X K) {r s t : ∀ i, Row (K i)}
    (hr : RowData X r) (hs : RowData X s) (ht : RowData X t) (j : Fin 4) :
    P X (fun i => signedMinor (r i) (s i) (t i) j) := by
  have term (a b c : Fin 3) := hK.mul
    (hK.mul (hr (j.succAbove a)) (hs (j.succAbove b))) (ht (j.succAbove c))
  have hd := hK.sub (hK.add (hK.add
    (hK.sub (hK.sub (term 0 1 2) (term 0 2 1)) (term 1 0 2))
    (term 1 2 0)) (term 2 0 1)) (term 2 1 0)
  apply (hK.mul (hK.pow (hK.neg hK.one) (P.const X j.val)) hd).congr
  intro i
  rw [signedMinor, Matrix.det_fin_three]
  rfl

/-- Only field elements are stored, in the order used by the raw bilinear form. -/
def coeffs {F : Type} (b : Raw F) : F × F × F × F :=
  (b.e, b.t, b.u, b.f)

private theorem four_minors (hK : PField X K) {r s t : ∀ i, Row (K i)}
    (hr : RowData X r) (hs : RowData X s) (ht : RowData X t) :
    P X (fun i => coeffs (cofactors (r i) (s i) (t i))) := by
  have h := minor hK hr hs ht
  exact (h 0).pair ((h 1).pair ((h 2).pair (h 3)))

variable {G : I → Type} [∀ i, DecidableEq (G i)]

/-- Computing the coefficients only requires the jets at the three supplied
points and their equality tests. The ambient point set is never enumerated. -/
theorem through (hK : PField X K) (D : ∀ i, Covers (G i) (K i))
    (p q r : ∀ i, G i)
    (hpq : P X (fun i => decide (p i = q i)))
    (hpr : P X (fun i => decide (p i = r i)))
    (hqr : P X (fun i => decide (q i = r i)))
    (hp : JetData X (fun i => (D i).left.jet (p i)) ∧
      JetData X (fun i => (D i).right.jet (p i)))
    (hq : JetData X (fun i => (D i).left.jet (q i)) ∧
      JetData X (fun i => (D i).right.jet (q i)))
    (hr : JetData X (fun i => (D i).left.jet (r i)) ∧
      JetData X (fun i => (D i).right.jet (r i))) :
    P X (fun i => coeffs ((D i).through (p i) (q i) (r i))) := by
  obtain ⟨p₀,p₁,p₂⟩ := jet_rows hK hp.1 hp.2
  obtain ⟨q₀,q₁,_⟩ := jet_rows hK hq.1 hq.2
  have r₀ := (jet_rows hK hr.1 hr.2).1
  have h := P.ite hpq
    (P.ite hpr (four_minors hK p₀ p₁ p₂) (four_minors hK p₀ p₁ r₀))
    (P.ite hpr (four_minors hK p₀ p₁ q₀)
      (P.ite hqr (four_minors hK q₀ q₁ p₀) (four_minors hK p₀ q₀ r₀)))
  apply h.congr
  intro i
  unfold Covers.through Covers.constraints
  split_ifs <;> rfl


/-- Test a form on the Frobenius graph. At infinity the result is the
leading coefficient. At a finite point the other coordinate is a q-th power. -/
private theorem graph_eval (hK : PField X K) {b : ∀ i, Raw (K i)}
    (hb : P X (fun i => coeffs (b i))) {q : I → ℕ} (hq : P X q)
    {z : ∀ i, Option (K i)} (hz : P X z) :
    P X (fun i => (b i).eval (z i) (frob (q i) (z i))) := by
  apply hz.optionCases
  · intro L Y σ hσ hn
    apply (hb.fst.pull hσ).congr
    intro l
    rw [hn l]
    rfl
  · intro L Y σ hσ x hs hx
    have h := hK.pull hσ
    have ha := hb.pull hσ
    have hy := h.pow hx (hq.pull hσ)
    have he := h.mul (h.mul ha.fst hx) hy
    have ht := h.mul ha.snd.fst hx
    have hu := h.mul ha.snd.snd.fst hy
    apply (h.add (h.add (h.add he ht) hu) ha.snd.snd.snd).congr
    intro l
    rw [hs l]
    rfl

theorem mult [∀ i, DecidableEq (K i)] (hK : PField X K) {b : ∀ i, Raw (K i)}
    (hb : P X (fun i => coeffs (b i))) {q : I → ℕ} (hq : P X q)
    {z : ∀ i, Option (K i)} (hz : P X z) :
    P X (fun i => (b i).mult (q i) (z i)) := by
  have hd := hK.add (hK.mul hb.fst hb.snd.snd.snd) (hK.mul hb.snd.fst hb.snd.snd.fst)
  exact P.ite (hK.isZero (graph_eval hK hb hq hz))
    (P.ite (hK.isZero hd) hq.succ (P.const X 1)) (P.const X 0)

end BinaryPT.Plane
