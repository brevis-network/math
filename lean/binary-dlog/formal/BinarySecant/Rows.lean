import BinarySecant.Pencil
import BinarySecant.RowReduction
import BinarySecant.RowGeometry
import Mathlib.Data.Matrix.Mul

/-!
# A solution of the single circle chart satisfies the secant equations

Pair totals split into rational boundary corrections and the character
on the trace fiber. For the two translated divisors their nonrational
coefficients agree by the evenness of d. On subtracting the two rational
sums the remaining grid row has a single universal right side.
-/

namespace BinarySecant.Rows

open BinaryCircle _root_.Matrix

variable {T Γ X I S R : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [Fintype T] [Fintype X] [DecidableEq I] [CommRing S] [CommRing R]
  {q : ℕ} {u : Rˣ} {D : Data T Γ X I R} {d : T → R} {p : X → R}

/-- Apply the boundary correction to a translated grid. The shift
formula will follow from the two-tag enumeration of the pencil. -/
theorem of_shifted (P : Pencil D) (H : D.Valid q u)
    (red : S →+* R) (w : I → S) (r : Active T) (special : Finset (I × I))
    (h : Sˣ) (M : Matrix (I × I) X S) (hv : h.val = (q:S)+1)
    (G : GeometryRows P r special h M)
    (even : ∀ t, d (-t) = d t)
    (fiber : ∀ t, p (D.label true t) = D.theta d true t + D.theta d true (D.partner true t))
    (circle : ∀ i k, (∑ x, (D.mult true (index r) i k x : R) * p x) =
      D.total d true (D.b true - index r) i + D.total d true (D.b true + index r) k)
    (shifted : ∀ (s : T) (i : I),
      D.total d true (D.b true - 2 • s) (P.τ s i) =
        (∑ t, if i=P.v (t+s) then d (D.b true - 2 • t) else 0) +
        d (2 • s) * red (w i)) :
    M.map red *ᵥ p = d (index r) • (red ∘ height h special w) := by
  funext a
  have second := shifted (-r.val) a.2
  rw [smul_neg, sub_neg_eq_add, even] at second
  simp only [← sub_eq_add_neg] at second
  have he := circle (P.τ r.val a.1) (P.τ (-r.val) a.2)
  unfold index at he
  rw [shifted,second] at he
  have hh := split_sum red hv (fun t => P.v (t+r.val)) (fun t => P.v (t-r.val))
    (H.z_inj true) (n:=mult P r a) (M:=M a) (p:=p) (d:=fun t => d (D.b true - 2 • t))
    (G.boundary a) (G.regular a) (G.boundary_mult a)
    (boundary H true p even fiber) (G.interior a)
  exact cancel red h special a w _ _ _ _ (hh.symm.trans he)


variable [Fintype (Trace D)]

/-- Only the circle rows at index 2r are needed to obtain this vector
equation. In particular the proof never uses a double-point pencil. -/
theorem eqn_at (P : Pencil D) (H : D.Valid q u)
    (red : S →+* R) (C : Trace D → S) (hred : ∀ t, red (C t) = (D.χ t.val).val)
    (w : I → S) (wf : ∀ i, w i = ∑ t with P.k t = i, C t)
    (r : Active T) (special : Finset (I × I)) (h : Sˣ) (M : Matrix (I × I) X S)
    (hv : h.val = (q:S)+1) (G : GeometryRows P r special h M)
    (even : ∀ t, d (-t) = d t)
    (fiber : ∀ t, p (D.label true t) = D.theta d true t + D.theta d true (D.partner true t))
    (circle : ∀ i k, (∑ x, (D.mult true (index r) i k x : R) * p x) =
      D.total d true (D.b true - index r) i + D.total d true (D.b true + index r) k) :
    M.map red *ᵥ p = d (index r) • (red ∘ height h special w) := by
  refine of_shifted P H red w r special h M hv G even fiber circle ?_
  intro s i
  rw [P.total H d s i red C hred,wf,two_nsmul]

/-- Every solution of the single chart satisfies the weighted secant row
equations for every active index. -/
theorem eqn (sol : Single D d p) (P : Pencil D) (H : D.Valid q u)
    (red : S →+* R) (C : Trace D → S) (hred : ∀ t, red (C t) = (D.χ t.val).val)
    (w : I → S) (wf : ∀ i, w i = ∑ t with P.k t = i, C t)
    (r : Active T) (special : Finset (I × I)) (h : Sˣ) (M : Matrix (I × I) X S)
    (hv : h.val = (q:S)+1) (G : GeometryRows P r special h M) :
    M.map red *ᵥ p = d (index r) • (red ∘ height h special w) :=
  eqn_at P H red C hred w wf r special h M hv G sol.even sol.fiber (sol.circle _)

/-- Specialization for the canonical set of tangencies and the lifted
character, with all coefficients written as explicit finite formulas. -/
theorem eqn_canonical (sol : Single D d p) (P : Pencil D) (H : D.Valid q u)
    (red : S →+* R) (C : Trace D → Sˣ) (hred : ∀ t, red (C t).val = (D.χ t.val).val)
    (r : Active T) (h : Sˣ) (M : Matrix (I × I) X S) (hv : h.val = (q:S)+1)
    (G : GeometryRows P r (Finset.univ.image (fun t : Trace D => (P.k t,P.k (P.shift t)))) h M) :
    M.map red *ᵥ p = d (index r) • (red ∘ height h
      (Finset.univ.image (fun t : Trace D => (P.k t,P.k (P.shift t))))
      (fun i => ∑ t with P.k t = i, (C t).val)) :=
  eqn sol P H red (fun t => (C t).val) hred _ (fun _ => rfl) r _ h M hv G

end BinarySecant.Rows
