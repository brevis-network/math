import BinaryHecke.Bridge
import BinaryHecke.Weak

/-!
# Identifying the geometric target and the projected logarithm

For an arbitrary projected logarithm, the restriction to the multiplicative
group and each further prime-power projection is surjective.  The point
functions are the actual horizontal linear functions in the Weierstrass
model, including their double zero in the order-two case.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Residues

variable {K : Type*} [Field K] {m M : ℕ}

/-- Surjectivity of the projected log on units, independent of the choice
of the ambient generator. -/
theorem projection_onto [Fintype K] (W : Projection K M m)
    (hK : Fintype.card K - 1 = M) (hd : m ∣ M) :
    Function.Surjective (fun x : Kˣ => W.log x.val) := by
  have hM : 0 < M := by rw [← hK]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hd hM).ne'⟩
  obtain ⟨g,hg,ho,_⟩ := BinaryLog.Model.exists_full_generator K
  rw [Nat.card_eq_fintype_card,hK] at ho
  have hs : orderOf (g^(M/m)) = m := by
    have h₁ : orderOf g ≠ 0 := ho.symm ▸ hM.ne'
    have h₂ : m ∣ orderOf g := ho.symm ▸ hd
    rw [← ho]
    exact orderOf_pow_orderOf_div h₁ h₂
  intro v
  have hp : (W.γ ^ v.val)^m = 1 := by rw [pow_right_comm,W.pow,one_pow]
  obtain ⟨i,_,hi⟩ := (IsPrimitiveRoot.iff_orderOf.mpr hs).eq_pow_of_pow_eq_one hp
  refine ⟨Units.mk0 (g^i) (pow_ne_zero _ hg), ?_⟩
  apply ZMod.val_injective m
  apply pow_injOn_Iio_orderOf (x := W.γ)
  · rw [Set.mem_Iio, W.order]
    exact ZMod.val_lt _
  · rw [Set.mem_Iio, W.order]
    exact ZMod.val_lt _
  · change W.γ ^ (W.log (g^i)).val = _
    rw [W.value _ (pow_ne_zero _ hg),pow_right_comm]
    exact hi

variable {A : Type*} [CommRing A]

/-- The scalar target at a prime-power component. -/
def localLog (W : Projection K M m) (π : ZMod m →+* A) (u : Kˣ) : A :=
  π (W.log u.val)

theorem localLog_mul (W : Projection K M m) (π : ZMod m →+* A)
    (x y : Kˣ) : localLog W π (x*y) = localLog W π x + localLog W π y := by
  rw [localLog, Units.val_mul, W.add _ _ x.ne_zero y.ne_zero, map_add]
  rfl

theorem localLog_onto [Fintype K] (W : Projection K M m) (π : ZMod m →+* A)
    (hK : Fintype.card K - 1 = M) (hd : m ∣ M) (hp : Function.Surjective π) :
    Function.Surjective (localLog W π) :=
  hp.comp (projection_onto W hK hd)

variable {E Fun Div : Type*} [AddCommGroup E] [CommGroup Fun] [AddCommGroup Div]
  {q N k : ℕ} [CharP K 2] {D : Elliptic.Data q N E K} {a c : K}
  {model : Anti.Ordinary D a c} {r : Fun →* Four Kˣ} {pull : Fun → Fun}

/-- The sole divisor identity needed at the input points. It can be
supplied by the standard divisor formula for x minus an abscissa. -/
def Horizontal (V : Weak.Evaluation model r pull) (div : Fun → Div)
    (pt : D.twist → Div) : Prop :=
  ∀ x : D.twist, x ≠ 0 →
    div (V.poly (Polynomial.X + Polynomial.C (D.x x.val)) 0) =
      pt x + pt (-x) - 2 • pt 0

theorem horizontal (V : Weak.Evaluation model r pull)
    (W : Projection K (q^N-1) m) (π : ZMod m →+* A)
    (hq : q = 2^k) {div : Fun → Div} {pt : D.twist → Div}
    (hdiv : Horizontal V div pt) :
    ∀ x, x ≠ 0 → ∃ a, div a = pt x + pt (-x) - 2 • pt 0 ∧
      (r a).2.1 = (r a).1 ^ q ∧ localLog W π (r a).1 = (π ∘ target D W) x := by
  intro x hx
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have hz := D.fixed_anti hn x.property
  obtain ⟨he, hr⟩ := V.horizontal hq hz
  refine ⟨_, hdiv x hx, hr, ?_⟩
  rw [localLog,he]
  rfl

end BinaryHecke.Bridge
