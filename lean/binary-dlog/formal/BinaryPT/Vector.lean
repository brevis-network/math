import BinaryPT.VectorPack
import BinaryPT.Dense

/-!
# Uniform arithmetic in polynomial-basis extensions

Each operation computes the fixed-length coefficient list of its result.
The degree bounds the number of coefficients. Inversion uses only the
binary digits of the exponent, even when the extension has large order.
-/

namespace BinaryPT

open BinaryCircle BinaryCircle.VectorField

variable {I : Type} {X : I → Tree} {k : I → Type} [∀ i, Pack (k i)]
  {d : I → ℕ} {cs : ∀ i, List (k i)}

theorem P.vectorOfFn {f : ∀ i, Fin (d i) → k i}
    (hd : P X d) (hs : Small X d) (hf : PF X f) :
    P X (fun i => VectorField.ofFn (cs i) (f i)) := by
  apply P.of_vectorCoeffs
  apply (hd.ofFn hs hf).congr
  intro i
  exact congrArg List.ofFn (funext fun j => (coeffs_ofFn _ _ j).symm)

namespace PField

variable [∀ i, Field (k i)] {x y : ∀ i, E (cs i) (d i)}

theorem vectorOfList (hk : PField X k) (hd : P X d) (hs : Small X d)
    {v : ∀ i, List (k i)} (hv : P X v) :
    P X (fun i => VectorField.ofList (cs i) (d i) (v i)) := by
  unfold VectorField.ofList
  apply hd.vectorOfFn hs
  intro J Y σ h j hj
  exact ((hv.pull h).listGetD hj.finVal (hk.zero.pull h)).congr fun t => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_toArray]

theorem vectorConstant (hk : PField X k) (hd : P X d) (hs : Small X d)
    {a : ∀ i, k i} (ha : P X a) :
    P X (fun i => constant (cs i) (d i) (a i)) := by
  unfold constant
  apply hd.vectorOfFn hs
  intro J Y σ h j hj
  exact (hj.finVal.eq (P.const Y 0)).ite (ha.pull h) (hk.zero.pull h)

private theorem vectorZero (hk : PField X k) (hd : P X d) (hs : Small X d) :
    P X (fun i => (0 : E (cs i) (d i))) :=
  hd.vectorOfFn hs (f := fun i _ => (0 : k i)) fun {_ _ _} h {_} _ => hk.zero.pull h

private theorem vectorAdd (hk : PField X k) (hd : P X d) (hs : Small X d)
    (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  hd.vectorOfFn hs (f := fun i j => (x i).coeffs j + (y i).coeffs j)
    fun {_ _ _} h {_} hj => hk.addFn h (hx.vectorCoeffFn h hj) (hy.vectorCoeffFn h hj)

private theorem vectorNeg (hk : PField X k) (hd : P X d) (hs : Small X d)
    (hx : P X x) : P X (fun i => -x i) :=
  hd.vectorOfFn hs (f := fun i j => -(x i).coeffs j)
    fun {_ _ _} h {_} hj => hk.negFn h (hx.vectorCoeffFn h hj)

private theorem pow_eq_binary {A : Type} [Monoid A] (x : A) (n : ℕ) :
    x ^ n = npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

variable [∀ i, DecidableEq (k i)]

/-- For monic divisors the division-free reduction agrees coefficient
by coefficient with ordinary dense polynomial division. -/
theorem extensionReduce (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d)
    {v : ∀ i, List (k i)} (hv : P X v) :
    P X (fun i => VectorField.reduce (M i).cs (d i) (v i)) := by
  apply hk.vectorOfList hd hs
  apply (hk.denseRem hv hM).congr
  intro i
  rw [Reduction.rem, Reduction.aux_eq (M i).monic (M i).degree]
  rfl

/-- Reducing the indeterminate works also in degree one. -/
theorem extensionGen (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d) :
    P X (fun i => (M i).gen) :=
  hk.extensionReduce M hM hd hs (hk.zero.cons hk.one.singleton)

private theorem extensionMul (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d) :
    PF₂ X (fun i (x y : (M i).Extension) => x * y) := by
  intro J Y σ h x y hx hy
  exact (hk.pull h).extensionReduce (fun j => M (σ j)) (hM.pull h) (hd.pull h) (hs.pull h)
    ((hk.pull h).denseMul hx.vectorCoeffs hy.vectorCoeffs)

variable [∀ i, Fintype (k i)]

/-- Apply the constant embedding by writing the zeroth coefficient and
padding the remaining entries with zero. -/
theorem extensionMap (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hd : P X d) (hs : Small X d) :
    PF X (fun i => ⇑(algebraMap (k i) (M i).Extension)) := by
  intro J Y σ h a ha
  exact (hk.pull h).vectorConstant (cs := fun j => (M (σ j)).cs) (hd.pull h) (hs.pull h) ha

/-- A uniform arithmetic program for the entire family of certified
extensions. Only the order of the coefficient field is used for inversion. -/
theorem extension (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d)
    (hq : P X (fun i => Fintype.card (k i))) :
    PField X (fun i => (M i).Extension) := by
  have hb : Bounded X (fun i => (M i).Extension) := hk.bounded.vector hs
  have hf : ∀ i, FaithfulPack (M i).Extension := by
    have := hk.faithful
    intro i
    infer_instance
  have hz : P X (fun i => (0 : (M i).Extension)) := hk.vectorZero hd hs
  have ho : P X (fun i => (1 : (M i).Extension)) := hk.vectorConstant hd hs hk.one
  have hmul : PF₂ X (fun i (x y : (M i).Extension) => x * y) := hk.extensionMul M hM hd hs
  refine ⟨hb, hf, hz, ho, ?_, hmul, ?_, ?_⟩
  · intro J Y σ h x y hx hy
    exact (hk.pull h).vectorAdd (hd.pull h) (hs.pull h) hx hy
  · intro J Y σ h x hx
    exact (hk.pull h).vectorNeg (hd.pull h) (hs.pull h) hx
  · intro J Y σ h x hx
    have hn := ((hq.npow hd hs).nsub (P.const X 2)).pull h
    have hp := P.monoidPow (ho.pull h) (hmul.pull h) (hb.pull h) hx hn
    apply ((hx.eq (hz.pull h)).ite (hz.pull h) hp).congr
    intro j
    rw [pow_eq_binary]
    rfl

/-- The modulus list itself supplies both the degree and its numerical
bound, without a separate input for the degree. -/
theorem extensionOfCoeffs (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hq : P X (fun i => Fintype.card (k i))) :
    PField X (fun i => (M i).Extension) := by
  have he (i : I) : (M i).cs.length.pred = d i := by rw [(M i).length, Nat.pred_succ]
  exact hk.extension M hM (hM.length.pred.congr he) (hM.length_small.pred.congr he) hq

end PField
end BinaryPT
