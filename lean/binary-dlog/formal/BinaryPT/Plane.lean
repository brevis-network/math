import BinaryPT.PlaneJets
import BinaryCircle.FinitePlan

/-!
# Queries on the two finite pencils

For each pencil the center and half-point determine a change of coordinates.
The marked point determines the second translation. The two ordered divisors
supply three points for the plane, allowing coincidences.
-/

namespace BinaryPT.Plane

open BinaryCircle BinaryCircle.Plane BinaryHecke.Model

variable {I : Type} {X : I → Tree}
  {T k J : I → Type} [∀ i, AddCommGroup (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Field (k i)] [∀ i, Field (J i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (J i)] [∀ i, Fintype (k i)] [∀ i, Pack (J i)]
  {A C : ∀ i, k i} {j : I → Bool}
  (B : ∀ i, PointChoices (T i) (Point (J i) (A i) (C i))) (hc : ∀ i, C i ≠ 0)
  (hJ : PField X J)
  (hA : P X (fun i => algebraMap (k i) (J i) (A i)))
  (hC : P X (fun i => algebraMap (k i) (J i) (C i)))
  (hk : P X (fun i => Fintype.card (k i)))
  (hcenter : P X (fun i => (B i).center (j i)))
  (hhalf : P X (fun i => (B i).half (j i)))

include hJ hA hC hk hcenter hhalf

theorem coverLabel {z : ∀ i, Point (J i) (A i) (C i)} (hz : P X z) :
    P X (fun i => (B i).coverLabel (hc i) (j i) (z i)) := by
  have hp := hJ.subPoint hA (hJ.subPoint hA hz hcenter) hhalf
  have hu := (horizontal hJ hp).value.congr fun _ => Jet.horizontal_value _
  exact project hJ (transform hc hJ hC hk hhalf hu)

variable [∀ i, CharP (J i) 2] (hmarked : P X (fun i => (B i).marked))

include hmarked

/-- The two translations are the same for all three arguments of the plane. -/
theorem coefficients (hr : ∀ i, (B i).marked ≠ -(B i).marked)
    {p q r : ∀ i, Point (J i) (A i) (C i)} (hp : P X p) (hq : P X q) (hr' : P X r) :
    P X (fun i => coeffs (((B i).charts (hc i) (j i) (hr i)).through (p i) (q i) (r i))) := by
  let D := fun i => (B i).charts (hc i) (j i) (hr i)
  have hleft := hJ.addPoint hA hcenter hhalf
  have hright := hJ.subPoint hA hleft hmarked
  have jets {z : ∀ i, Point (J i) (A i) (C i)} (hz : P X z) :
      JetData X (fun i => (D i).left.jet (z i)) ∧
      JetData X (fun i => (D i).right.jet (z i)) :=
    ⟨move_horizontal hc hJ hC hk hhalf (hJ.subPoint hA hz hleft),
     move_horizontal hc hJ hC hk hhalf (hJ.subPoint hA hz hright)⟩
  exact through hJ D p q r (hJ.pointEq hp hq) (hJ.pointEq hp hr') (hJ.pointEq hq hr')
    (jets hp) (jets hq) (jets hr')

/-- A failed separation test has exactly the zero output specified by the
finite plan. Otherwise the first three entries determine the multiplicity. -/
theorem multiplicities {q : I → ℕ} (hq : P X q) {a : ∀ i, T i}
    {u v : ∀ i, Fin (q i + 1)}
    (hleft : P X (fun i => (B i).divisor (q i) ((B i).representative (j i) - a i) (u i)))
    (hright : P X (fun i => (B i).divisor (q i) ((B i).representative (j i) + a i) (v i)))
    {x : ∀ i, Option (J i)} (hx : P X x) :
    P X (fun i => (B i).multiplicities (hc i) (q i) (j i) (a i) (u i) (v i) (x i)) := by
  apply (hJ.pointEq hmarked (hJ.negPoint hmarked)).boolCases
  · intro L Y σ _ he
    apply (P.const Y 0).congr
    intro l
    rw [PointChoices.multiplicities, dif_neg (not_not.mpr (of_decide_eq_true (he l)))]
  · intro L Y σ hs he
    have hr : ∀ l, (B (σ l)).marked ≠ -(B (σ l)).marked :=
      fun l => of_decide_eq_false (he l)
    have hb := coefficients (fun l => B (σ l)) (fun l => hc (σ l)) (hJ.pull hs)
      (hA.pull hs) (hC.pull hs) (hk.pull hs) (hcenter.pull hs) (hhalf.pull hs)
      (hmarked.pull hs) hr (hleft.fst.pull hs) (hleft.snd.pull hs) (hright.fst.pull hs)
    apply (mult (hJ.pull hs) hb (hq.pull hs) (hx.pull hs)).congr
    intro l
    rw [(B (σ l)).multiplicities_eq _ _ _ _ _ _ (hr l)]

end BinaryPT.Plane
