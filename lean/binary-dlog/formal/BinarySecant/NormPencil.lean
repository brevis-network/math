import BinarySecant.Norm
import BinarySecant.Pencil
import BinaryCircle.LiftCharacter

/-!
# The lifted character on the actual pencil

The quadratic trace fiber is a torsor for the kernel of the trace.
The character of the circle equations uses the negative exponent,
so the positive-exponent lift is inverted before performing any sums.
-/

noncomputable section
namespace BinarySecant.Norm

open BinaryCircle BinaryHecke.Old BinaryHermite BinaryHermite.Square

variable {T Γ X I B : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing B]

section Torsor

/-- Translation by a fixed lift identifies the kernel and the trace fiber. -/
def traceEquiv (D : Data T Γ X I B) (v : Trace D) : Trace D ≃ D.tr.ker where
  toFun t := ⟨t.val-v.val, AddMonoidHom.mem_ker.mpr
    (by rw [map_sub,t.property,v.property,sub_self])⟩
  invFun y := ⟨y.val+v.val, by rw [map_add,AddMonoidHom.mem_ker.mp y.property,
    zero_add,v.property]⟩
  left_inv t := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

theorem trace_card (D : Data T Γ X I B) [Fintype (Trace D)] (onto : Function.Surjective D.tr) :
    Fintype.card (Trace D) = Nat.card D.tr.ker := by
  obtain ⟨v,hv⟩ := onto (D.b true)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (traceEquiv D ⟨v,hv⟩)

variable {D : Data T Γ X I B} (P : Pencil D) [Fintype (Trace D)] [DecidableEq I]

def special : Finset (I × I) :=
  Finset.univ.image (fun t => (P.k t, P.k (P.shift t)))

def push {R : Type*} [CommRing R] (χ : Trace D → Rˣ) (i : I) : R :=
  ∑ t with P.k t = i, (χ t).val

theorem card_special : (special P).card = Fintype.card (Trace D) := by
  rw [special, Finset.card_image_of_injective _ P.special_injective, Finset.card_univ]

end Torsor

variable {n a q d : ℕ}
local notation "Z" => ZMod ((remaining n q)^2)

variable (s : Square n a q d) {D : Data T Γ X I (ZMod (remaining n q))} (P : Pencil D)

/-- The lift needed on the trace fiber, using only the two permutations
that act on the special rows. -/
structure Raised where
  χ : Trace D → Zˣ
  red : ∀ t, reduce (remaining n q) (χ t).val = (D.χ t.val).val
  inverse : ∀ t, χ (P.conj t) = (χ t)⁻¹
  shift : ∀ t, χ (P.shift t) = χ t * s.lift.u^2

/-- Restrict and invert the positive-exponent character. The shift
is by minus the marked point. -/
def from_character (C : FlagAtlas.Character D.σ D.A s.lift.u)
    (red : ∀ t, reduce (remaining n q) (C.χ t).val = ((D.χ t)⁻¹).val) : Raised s P where
  χ t := (C.χ t.val)⁻¹
  red t := by
    have hu : Units.map (reduce (remaining n q)).toMonoidHom (C.χ t.val) = (D.χ t.val)⁻¹ :=
      Units.ext (red _)
    change (Units.map (reduce (remaining n q)).toMonoidHom (C.χ t.val)⁻¹).val = _
    rw [map_inv,hu,inv_inv]
  inverse t := by
    have ht : C.χ (D.σ t.val) = (C.χ t.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← C.add]
      exact C.trivial _ (by rw [map_add,D.invol,add_comm])
    rw [P.conj_val, ht]
  shift t := by
    have he := C.add (t.val-D.A) D.A
    rw [sub_add_cancel,C.marked] at he
    rw [P.shift_val,he,mul_inv,mul_assoc,inv_mul_cancel,mul_one]

/-- The character is obtained from validity of the circle model. -/
theorem lifted [Fintype T] [Fintype Γ] {u : (ZMod (remaining n q))ˣ}
    (H : D.Valid q u) (hT : Fintype.card T ≤ 2*q) (hG : Nat.card D.tr.ker ≤ 2*q) :
    Nonempty (Raised s P) := by
  obtain ⟨C,hC⟩ := FlagAtlas.exists_character s H hT hG
  exact ⟨from_character s P C hC⟩

variable [Fintype (Trace D)] [Fintype I] [DecidableEq I]
  (C : Raised s P) (h : (ZMod ((remaining n q)^2))ˣ) (hh : h.val = (q:ZMod ((remaining n q)^2))+1) (card : Fintype.card I = q+1)

include hh card in
theorem for_pencil :
    ((q:Z)+1)*weighted (weight h (special P)) (height h (special P) (push P C.χ))
        (height h (special P) (push P C.χ)) =
      2*(Fintype.card (Trace D) : Z)*((q:Z)-s.lift.u.val^2)*((q:Z)-(s.lift.u⁻¹).val^2) ∧
    (∑ i, push P C.χ i) = 0 :=
  on_grid q h s.lift.u C.χ P.k P.conj P.shift (push P C.χ) (special P) hh card
    s.lift.two s.lift.four P.conj_ne P.k_iff C.inverse C.shift (fun _ => rfl)
    P.special_injective rfl

include hh card in
/-- Exact square-modulus precision. Nonemptiness of the trace fiber
comes from surjectivity alone. -/
theorem exact_pencil (onto : Function.Surjective D.tr) (hG : Nat.card D.tr.ker ≤ 2*q) :
    (∃ v : Z, IsUnit v ∧ weighted (weight h (special P))
        (height h (special P) (push P C.χ)) (height h (special P) (push P C.χ)) = (remaining n q:Z)*v) ∧
    (∑ i, push P C.χ i) = 0 := by
  obtain ⟨norm,zero⟩ := for_pencil s P C h hh card
  have hp : 0 < Fintype.card (Trace D) := by
    obtain ⟨x,hx⟩ := onto (D.b true)
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have hb := (trace_card D onto).le.trans hG
  exact ⟨Gram.exact_norm s hp hb norm, zero⟩

end BinarySecant.Norm

