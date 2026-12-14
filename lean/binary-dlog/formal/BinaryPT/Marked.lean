import BinaryCircle.MarkedConstruction
import BinaryPT.Point
import BinaryPT.Rabin

/-!
# Computing the marked extension modulus

The denominator and correction are built together by a right fold.
For each suffix both coefficient lists have length at most twice the
length of the input list plus one. The search for the trial parameter
uses the given enumeration of the base field.
-/

namespace BinaryPT.Marked

open BinaryCircle BinaryHecke BinaryTwo BinaryLog.Search

private def update {F α : Type} [Field F] (u : α → F) (j : α)
    (p : List F × List F) : List F × List F :=
  let a := u j
  let f := [a^2, a + a, 1]
  (Dense.mul f p.1, Dense.add (Dense.mul f p.2) (Dense.mul [0, 0, a] p.1))

private theorem fold_eq_accumulate {F α : Type} [Field F] (u : α → F) (xs : List α) :
    xs.foldr (update u) ([1], []) = MarkedPolynomial.accumulate u xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, ih]; rfl

variable {I : Type} {X : I → Tree} {k : I → Type}
  [∀ i, Field (k i)] [∀ i, Pack (k i)]

private theorem fold_width {α : I → Type} [∀ i, Pack (α i)]
    (hk : PField X k) (u : ∀ i, α i → k i) {xs : ∀ i, List (α i)} (hxs : P X xs) :
    ∃ e : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (update (u i)) ([1], []))).width ≤ ((X i).width + 2)^e := by
  have hb := hk.bounded.list ((Small.const X 2).mul hxs.length_small).succ
  obtain ⟨e, he⟩ := hb.prod hb
  refine ⟨e, fun i j _ => ?_⟩
  rw [fold_eq_accumulate]
  obtain ⟨h₁, h₂⟩ := MarkedPolynomial.accumulate_length (u i) ((xs i).drop j)
  have hl : 2 * ((xs i).drop j).length + 1 ≤ 2 * (xs i).length + 1 := by
    rw [List.length_drop]
    omega
  exact he i (⟨_, h₁.le.trans hl⟩, ⟨_, h₂.trans hl⟩)

/-- Simultaneous denominator and correction for a list of computable abscissae. -/
theorem accumulate {α : I → Type} [∀ i, Pack (α i)]
    {u : ∀ i, α i → k i} {xs : ∀ i, List (α i)}
    (hk : PField X k) (hu : PF X u) (hxs : P X xs) :
    P X (fun i => MarkedPolynomial.accumulate (u i) (xs i)) := by
  refine (hxs.foldr (f := fun i => update (u i)) (hk.one.singleton.pair (P.nil (A := k)))
    ?_ (fold_width hk u hxs)).congr fun i => fold_eq_accumulate _ _
  intro J Y σ h j p hj hp
  have hF := hk.pull h
  have ha := hu h hj
  have hs := (hF.mul ha ha).congr (fun t => (pow_two (u (σ t) (j t))).symm)
  have hf := hs.cons ((hF.add ha ha).cons hF.one.singleton)
  have hg := hF.zero.cons (hF.zero.cons ha.singleton)
  exact (hF.denseMul hf hp.fst).pair
    (hF.denseAdd (hF.denseMul hf hp.snd) (hF.denseMul hg hp.fst))

variable [∀ i, DecidableEq (k i)] [∀ i, Fintype (k i)] {d H q n : I → ℕ}
  {b : ∀ i, CurveSearch.Rational (k i) (d i) (H i)}
  {enc : ∀ i, k i ≃ Fin (q i)}

/-- Construct the coefficient list of the fibre at an arbitrary trial parameter. -/
theorem coefficients {t : ∀ i, k i} (hk : PField X k)
    (hA : P X (fun i => (b i).A)) (hc : P X (fun i => (b i).c))
    (hQ : P X (fun i => (b i).Q)) (hn : P X n) (hs : Small X n) (ht : P X t) :
    P X (fun i => MarkedPolynomial.coefficients (b i) (n i) (t i)) := by
  have hu : PF X (fun i => PairedSum.abscissa (b i).Q (n i)) := by
    intro J Y σ h j hj
    have hF := hk.pull h
    exact hF.pointX (hF.nsmulPoint (hA.pull h) hj.finVal.succ (hQ.pull h))
  have hxs := (hn.nsub (P.const X 1)).finRange (hs.sub (fun _ => 1))
  have hp := accumulate hk @hu hxs
  exact hk.denseAdd (hk.denseMul (hc.cons (ht.cons hk.one.singleton)) hp.fst) hp.snd

/-- Search the enumerated field, using its list length to obtain the Frobenius exponent. -/
theorem parameter (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hA : P X (fun i => (b i).A)) (hc : P X (fun i => (b i).c))
    (hQ : P X (fun i => (b i).Q)) (hn : P X n) (hs : Small X n) :
    P X (fun i => MarkedConstruction.parameter (enc i) (b i) (n i)) := by
  have hq : P X q := he.length.congr fun i => length_elements (enc i)
  unfold MarkedConstruction.parameter
  refine (he.find? ?_).getD hk.zero
  intro J Y σ h t _ ht
  have hf := coefficients (b := fun j => b (σ j)) (hk.pull h) (hA.pull h)
    (hc.pull h) (hQ.pull h) (hn.pull h) (hs.pull h) ht
  exact (hk.pull h).rabinCheck (hq.log2.pull h) (hq.small_log2.pull h) hf

/-- The selected degree-`d` extension modulus, represented by its ascending coefficients. -/
theorem modulus [∀ i, CharP (k i) 2]
    (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hA : P X (fun i => (b i).A)) (hc : P X (fun i => (b i).c))
    (hQ : P X (fun i => (b i).Q)) (hn : P X n) (hs : Small X n)
    (hd : ∀ i, 2 < d i) (heq : ∀ i, d i = 2 * n i) :
    P X (fun i => (MarkedConstruction.modulus (enc i) (b i) (hd i) (heq i)).cs) :=
  coefficients (b := b) hk hA hc hQ hn hs
    (parameter (b := b) (enc := enc) hk he hA hc hQ hn hs)

end BinaryPT.Marked
