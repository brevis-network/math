import BinaryCircle.True
import BinaryCircle.WeightNorm

/-!
# From quadratic equations on the two graphs to a solution over the base

The two restrictions are compared before taking their products with
coefficient conjugates. The only evaluations required are at the
translates of a lift of the Lang point. On this fiber the Frobenius
graph and the graph of translation give the same pair of coordinates.
-/

namespace BinaryCircle.Weight

variable {E E₁ Z Z₁ K M F F₁ F₂ A H : Type*}
  [AddCommGroup E] [AddCommGroup E₁] [AddCommGroup Z] [AddCommGroup Z₁]
  [CommGroup K] [CommGroup M] [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E}
  {pt : E → Z} {pt₁ : E₁ → Z₁} {conjugate : Z₁ → Z₁}
  {div : F → Z} {div₁ : F₁ → Z₁} {eval : F → K} {q m : ℕ}
  {κ : H →+ E₁} {S : Source π Q pt div eval q m}

/-- Functions over the quadratic constant field. Their conjugate
products are ground-field functions in the domain of the cover norm.
The values live in the larger field of a chosen lift. -/
structure QuadraticFunctions (C : Cover S π₁ ν pt₁ conjugate div₁ κ A M)
    (F₂ : Type*) where
  divisor : F₂ → Z₁
  bar : F₂ → F₂
  norm : F₂ → F₁
  value : F₂ → H → M
  div_bar : ∀ f, divisor (bar f) = conjugate (divisor f)
  div_norm : ∀ f, div₁ (norm f) = divisor f + divisor (bar f)
  eval_norm : ∀ f i, C.eval₁ (C.tr i (C.inc (norm f))) = value f i * value (bar f) i

namespace QuadraticFunctions

variable {C : Cover S π₁ ν pt₁ conjugate div₁ κ A M} (V : QuadraticFunctions C F₂)

/-- Before multiplying by conjugates, require the two original divisor
formulas and agreement on the lift orbit for both pairs of values. -/
def Section (D D' : Z₁) : Prop :=
  ∃ f g, V.divisor f = D ∧ V.divisor g = D' ∧
    ∀ i, V.value f i = V.value g i ∧ V.value (V.bar f) i = V.value (V.bar g) i

theorem compared {D D' : Z₁} (h : V.Section D D') :
    Compared conjugate div₁ C.normEval D D' := by
  obtain ⟨f,g,hf,hg,hv⟩ := h
  refine ⟨V.norm f,V.norm g,?_,?_,C.equal_norm ?_⟩
  · rw [V.div_norm,V.div_bar,hf]
  · rw [V.div_norm,V.div_bar,hg]
  · intro i
    rw [V.eval_norm,V.eval_norm,(hv i).1,(hv i).2]

/-- The Frobenius condition on individual lifts forces the agreement
in the section hypothesis. Both forms may be evaluated in a larger
ambient field containing their nonzero values. -/
theorem section_of_graph {X B : Type*} {D D' : Z₁} (f g : F₂)
    (hf : V.divisor f = D) (hg : V.divisor g = D')
    (Y : H → E₁) (r : E₁) (hy : ∀ i, π₁ (Y i) = Y i + r)
    (F₀ : E₁ → X) (fr : X → X) (hF : ∀ i, F₀ (π₁ (Y i)) = fr (F₀ (Y i)))
    (inc : M → B) (hi : Function.Injective inc) (plane barPlane : X → X → B)
    (hgraph : ∀ i,
      inc (V.value f i) = plane (F₀ (Y i)) (fr (F₀ (Y i))) ∧
      inc (V.value (V.bar f) i) = barPlane (F₀ (Y i)) (fr (F₀ (Y i))))
    (hplane : ∀ i,
      inc (V.value g i) = plane (F₀ (Y i)) (F₀ (Y i + r)) ∧
      inc (V.value (V.bar g) i) = barPlane (F₀ (Y i)) (F₀ (Y i + r))) :
    V.Section D D' := by
  refine ⟨f,g,hf,hg,?_⟩
  intro i
  have he := hF i
  rw [hy] at he
  exact ⟨hi (by rw [(hgraph i).1,(hplane i).1,he]),
    hi (by rw [(hgraph i).2,(hplane i).2,he])⟩

end QuadraticFunctions

/-- Construct the circle solution from the geometric source, the cover
and the two section divisors. All logarithm evaluations and all choices
of weights are produced in the proof. -/
theorem of_cover {T Γ X I E' J : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [Fintype X] [AddCommGroup E'] [Field J] {n l : ℕ}
    {D : Data T Γ X I (ZMod l)} {v k : (ZMod l)ˣ}
    (E₀ : BinaryHecke.Elliptic.Data q n E' J) (W : BinaryKummer.Projection J (q^n-1) l)
    {ev : F → Jˣ} {S₀ : Source π Q pt div ev q m}
    (C : Cover S₀ π₁ ν pt₁ conjugate div₁ κ A M) (V : QuadraticFunctions C F₂)
    (H₀ : Descent D π₁ ν Q k) (P₀ : Fibers D H₀.emb pt₁)
    (source : E₀.twist →+ E) (ψ : E₀.twist →+ T)
    (h : D.Valid q v) (hκ : k.val = (q:ZMod l))
    (h₂ : IsUnit (2:ZMod l)) (h₁ : IsUnit ((q:ZMod l)-1)) (hm : IsUnit (m:ZMod l))
    (hν : ∀ x, ν (π₁ x) = π (ν x))
    (hc : ∀ j a i j', V.Section (P₀.graph q j a i j') (P₀.plane j a i j'))
    (hπ : ∀ x, π (source x) = -source x)
    (hl : ∀ x, ∃ t, ν (H₀.emb t) = source x ∧ D.tr t = -ψ x ∧ D.χ t = 1)
    (hx : ∀ x : E₀.twist, x ≠ 0 → ∃ f,
      div f = pt (source x) + pt (-source x) - 2 • pt 0 ∧
        (ev f).val = E₀.alpha + E₀.x x.val) :
    ∃ d p, D.Solves d p ∧ BinaryHecke.Bridge.Relative ψ d (BinaryHecke.Bridge.target E₀ W) := by
  obtain ⟨B⟩ := C.laws hν k hκ (fun y => W.log y.val)
    (fun x y => W.add x.val y.val x.ne_zero y.ne_zero) h₁ hm h₂
  exact of_embedded E₀ W B H₀ P₀ source ψ h hκ h₂
    (fun j a i j' => V.compared (hc j a i j')) hπ hl hx

end BinaryCircle.Weight
