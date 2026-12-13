import DLog.ExactBall
import DLog.Exponentials

/-!
# Rational evaluation of all retained lattice points

A term is indexed by its Gaussian product and its integer coordinate list.
Only the coordinates within a single product must be distinct. Equal scalar
data at any two indices remain two contributions to the fixed-point sum.
-/

namespace DLog.RationalSum

open Finset DLog.ExactBall DLog.Exponentials DLog.Precision
open DLog.RationalInput (value)

variable {ι : Type*} {D ℓ : ℕ} {R : ℝ}

/-- Rational traversal data and a summand for each full coordinate list. -/
structure Product where
  center : List ℤ → ℚ
  sq : List ℚ
  scalar : List ℤ → Scalar

def Product.leaves (P : Product) (ℓ : ℕ) : Finset (List ℤ) :=
  rationalBall P.center P.sq (64 * (ℓ : ℚ))

/-- The two parts of the index distinguish products and points independently. -/
def indices (s : Finset ι) (P : ι → Product) (ℓ : ℕ) : Finset (Σ _ : ι, List ℤ) :=
  s.sigma fun i => (P i).leaves ℓ

def numerators (s : Finset ι) (P : ι → Product) (ℓ : ℕ) : ℤ × ℤ :=
  ∑ x ∈ indices s P ℓ, ((P x.1).scalar x.2).evaluate ℓ

def evaluate (s : Finset ι) (P : ι → Product) (ℓ : ℕ) : ℚ × ℚ :=
  evaluateSum (indices s P ℓ) (fun x => (P x.1).scalar x.2) ℓ

/-- The list seen by the rational scalar evaluator for this lattice point. -/
noncomputable def coords (Z : LatticeData D) (p : Z.Point) : List ℤ :=
  coordinates (Z.right ++ Enumeration.dual Z.left).reverse p

/-- Local geometric and factor identities on the retained points. -/
structure Product.Matches (P : Product) (w : ℂ) (Z : LatticeData D) (ℓ : ℕ) (R : ℝ) : Prop where
  sq_pos : ∀ q ∈ P.sq, 0 < q
  lengths_eq : lengths P.sq = (Z.right ++ Enumeration.dual Z.left).reverse
  center_eq : (fun z => (P.center z : ℝ)) = Z.center
  coefficient_eq : ∀ p ∈ Z.points R, value (P.scalar (coords Z p)).coefficient = w * Z.det
  recip_eq : ∀ p ∈ Z.points R,
    (Constants.invSqrtApprox (P.scalar (coords Z p)).gram (128 * ℓ) : ℂ) = Z.recipApprox
  gauss_eq : ∀ p ∈ Z.points R,
    (gaussian (P.scalar (coords Z p)).energy (128 * ℓ) : ℂ) = Z.gaussApprox p
  phase_eq : ∀ p ∈ Z.points R,
    value (unitRoot (P.scalar (coords Z p)).angle (128 * ℓ)) = Z.phaseApprox p

private theorem leaves_eq_map_aux (P : Product) {s : List ℝ} {c : List ℤ → ℝ}
    (hs : ∀ x ∈ s, 0 < x) (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hq : ∀ q ∈ P.sq, 0 < q) (hlen : lengths P.sq = s)
    (hc : (fun z => (P.center z : ℝ)) = c) :
    P.leaves ℓ = (ball c hs R).map (encode s) := by
  subst s c
  rw [Product.leaves, rationalBall_eq P.center hq (by positivity)]
  congr 1
  ext p
  rw [mem_ball, mem_ball, Real.sq_sqrt (by positivity), hR]
  push_cast
  rfl

theorem Product.leaves_eq_map {P : Product} {w : ℂ} {Z : LatticeData D}
    (hR : R ^ 2 = 64 * (ℓ : ℝ)) (hm : P.Matches w Z ℓ R) :
    P.leaves ℓ =
      (Z.points R).map (encode (Z.right ++ Enumeration.dual Z.left).reverse) :=
  leaves_eq_map_aux P Z.run.order.2 hR hm.sq_pos hm.lengths_eq hm.center_eq

theorem Product.factors_eq {P : Product} {w : ℂ} {Z : LatticeData D}
    (hm : P.Matches w Z ℓ R) (p : Z.Point) (hp : p ∈ Z.points R) :
    value ((P.scalar (coords Z p)).factors (128 * ℓ)) =
      w * Z.det * Z.recipApprox * Z.gaussApprox p * Z.phaseApprox p := by
  rw [Scalar.value_factors, hm.coefficient_eq p hp, hm.recip_eq p hp, hm.gauss_eq p hp,
    hm.phase_eq p hp]

variable {s : Finset ι} {P : ι → Product} {Z : ι → LatticeData D} {w : ι → ℂ}

/-- Reindex an arbitrary finite sum by the integer coordinates of each leaf.
This lemma applies to the integer pair before either coordinate is decoded. -/
theorem sum_indices {M : Type*} [AddCommMonoid M]
    (hR : R ^ 2 = 64 * (ℓ : ℝ)) (hm : ∀ i ∈ s, (P i).Matches (w i) (Z i) ℓ R)
    (f : ι → List ℤ → M) :
    (∑ x ∈ indices s P ℓ, f x.1 x.2) =
      ∑ x ∈ (latticeExpansion s w Z R).indices, f x.1 (coords (Z x.1) x.2) := by
  rw [indices, sum_sigma, Expansion.indices, sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [Product.leaves_eq_map hR (hm i hi), sum_map]
  rfl

/-- Equality holds for each of the two signed integer accumulators. -/
theorem numerators_eq (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hm : ∀ i ∈ s, (P i).Matches (w i) (Z i) ℓ R) :
    let E := latticeExpansion s w Z R
    numerators s P ℓ =
      (∑ x ∈ E.indices, numerator (110 * ℓ) (E.approxTerm x).re,
       ∑ x ∈ E.indices, numerator (110 * ℓ) (E.approxTerm x).im) := by
  let E := latticeExpansion s w Z R
  have hf (x : Σ i, (Z i).Point) (hx : x ∈ E.indices) :
      value (((P x.1).scalar (coords (Z x.1) x.2)).factors (128 * ℓ)) = E.approxTerm x :=
    Product.factors_eq (hm x.1 (mem_sigma.mp hx).1) x.2 (mem_sigma.mp hx).2
  rw [numerators, sum_indices hR hm (fun i z => ((P i).scalar z).evaluate ℓ)]
  apply Prod.ext
  · rw [Prod.fst_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Scalar.evaluate_eq, hf x hx]
  · rw [Prod.snd_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Scalar.evaluate_eq, hf x hx]

theorem evaluate_eq (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hm : ∀ i ∈ s, (P i).Matches (w i) (Z i) ℓ R) :
    value (evaluate s P ℓ) = (latticeExpansion s w Z R).output ℓ := by
  rw [evaluate, value_evaluateSum, Expansion.output_eq_sum]
  rw [sum_indices hR hm (fun i z =>
    rounded (110 * ℓ) (value (((P i).scalar z).factors (128 * ℓ))))]
  refine sum_congr rfl fun x hx => congrArg _ ?_
  exact Product.factors_eq (hm x.1 (mem_sigma.mp hx).1) x.2 (mem_sigma.mp hx).2

/-! ## Accumulation without constructing the set of complete assignments -/

/-- Visit the children of the current prefix and add the resulting subtotals.
Assignments inside the recursion are newest first, so the scalar receives
the reverse of the final prefix. -/
def foldLeaves {M : Type*} [AddCommMonoid M] (branch : List ℤ → Finset ℤ)
    (f : List ℤ → M) : ℕ → List ℤ → M
  | 0, z => f z.reverse
  | n + 1, z => ∑ i ∈ branch z, foldLeaves branch f n (i :: z)

/-- Every extension occurs once, with no merging of equal summand values. -/
theorem foldLeaves_eq {M : Type*} [AddCommMonoid M] (branch : List ℤ → Finset ℤ)
    (f : List ℤ → M) (n : ℕ) (z : List ℤ) :
    foldLeaves branch f n z =
      ∑ xs ∈ paths branch n z, f (z.reverse ++ xs) := by
  induction n generalizing z with
  | zero => simp [foldLeaves, paths]
  | succ n ih =>
    rw [foldLeaves, paths, sum_map, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [ih]
    refine sum_congr rfl fun xs _ => congrArg f ?_
    rw [List.reverse_cons, List.append_assoc]
    rfl

/-- Use the same product description at every node of the traversal. -/
@[noinline] def Product.accumulate (P : Product) (ℓ : ℕ) : ℤ × ℤ :=
  foldLeaves (rationalChoices P.center P.sq (64 * (ℓ : ℚ)))
    (fun xs => (P.scalar xs).evaluate ℓ) P.sq.length []

theorem Product.accumulate_eq (P : Product) (ℓ : ℕ) :
    P.accumulate ℓ = ∑ xs ∈ P.leaves ℓ, (P.scalar xs).evaluate ℓ := by
  simp only [accumulate, foldLeaves_eq, List.reverse_nil, List.nil_append, leaves, rationalBall]

/-- Compute each product description once, then sum its integer numerators. -/
def accumulate (s : Finset ι) (P : ι → Product) (ℓ : ℕ) : ℤ × ℤ :=
  ∑ i ∈ s, (P i).accumulate ℓ

theorem accumulate_eq (s : Finset ι) (P : ι → Product) (ℓ : ℕ) :
    accumulate s P ℓ = numerators s P ℓ := by
  rw [accumulate, numerators, indices, sum_sigma]
  exact sum_congr rfl fun i _ => (P i).accumulate_eq ℓ

def traverse (s : Finset ι) (P : ι → Product) (ℓ : ℕ) : ℚ × ℚ :=
  let v := accumulate s P ℓ
  ((v.1 : ℚ) / 2 ^ (110 * ℓ), (v.2 : ℚ) / 2 ^ (110 * ℓ))

theorem traverse_eq (s : Finset ι) (P : ι → Product) (ℓ : ℕ) :
    traverse s P ℓ = evaluate s P ℓ := by
  rw [traverse, accumulate_eq]
  rfl

/-- Products in a list are indexed by position. Repeated entries are retained. -/
def evaluateList (ps : List Product) (ℓ : ℕ) : ℚ × ℚ :=
  traverse univ ps.get ℓ

theorem evaluateList_eq {ps : List Product} {W : Fin ps.length → ℂ}
    {Y : Fin ps.length → LatticeData D} (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hm : ∀ i, (ps.get i).Matches (W i) (Y i) ℓ R) :
    value (evaluateList ps ℓ) = (latticeExpansion univ W Y R).output ℓ :=
  (congrArg value (traverse_eq univ ps.get ℓ)).trans (evaluate_eq hR (fun i _ => hm i))

/-! ## Sharing the coefficient and Gram determinant within each product -/

structure Input where
  center : List ℤ → ℚ
  sq : List ℚ
  coefficient : ℚ × ℚ
  gram : ℚ
  energy : List ℤ → ℚ
  angle : List ℤ → ℚ

def Input.toProduct (I : Input) : Product where
  center := I.center
  sq := I.sq
  scalar z := ⟨I.coefficient, I.gram, I.energy z, I.angle z⟩

/-- This is used only for comparison with the analytic expansion.
The executable evaluation uses `I.toProduct` directly. -/
noncomputable def Input.update (I : Input) (Z : LatticeData D) (ℓ : ℕ) : LatticeData D :=
  withApproximations Z I.gram (fun p => I.energy (coords Z p)) (fun p => I.angle (coords Z p)) ℓ

structure Input.Matches (I : Input) (w : ℂ) (Z : LatticeData D) : Prop where
  sq_pos : ∀ q ∈ I.sq, 0 < q
  lengths_eq : lengths I.sq = (Z.right ++ Enumeration.dual Z.left).reverse
  center_eq : (fun z => (I.center z : ℝ)) = Z.center
  coefficient_eq : value I.coefficient = w * Z.det

theorem Input.product_matches {I : Input} {w : ℂ} {Z : LatticeData D}
    (hm : I.Matches w Z) (ℓ : ℕ) (R : ℝ) :
    I.toProduct.Matches w (I.update Z ℓ) ℓ R where
  sq_pos := hm.sq_pos
  lengths_eq := hm.lengths_eq
  center_eq := hm.center_eq
  coefficient_eq _ _ := hm.coefficient_eq
  recip_eq _ _ := rfl
  gauss_eq _ _ := rfl
  phase_eq _ _ := rfl

/-- Sharing the fixed factors removes the per-point matching assumptions.
All approximate factors in the expansion are computed from the same input. -/
theorem evaluate_inputs_eq {I : ι → Input} (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hm : ∀ i ∈ s, (I i).Matches (w i) (Z i)) :
    value (evaluate s (fun i => (I i).toProduct) ℓ) =
      (latticeExpansion s w (fun i => (I i).update (Z i) ℓ) R).output ℓ :=
  evaluate_eq hR (fun i hi => Input.product_matches (hm i hi) ℓ R)

end DLog.RationalSum
