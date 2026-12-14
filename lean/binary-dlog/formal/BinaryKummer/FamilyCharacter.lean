import BinaryKummer.Global

/-!
# Computing the character coefficients by a bounded power search

The exponent loop runs only through the `d=q-1` powers in the small
field. All coefficient powers are taken directly in the composite ring.
The existence proof for `Global.Data` supplies correctness facts only.
-/

namespace BinaryKummer.Global

variable {I : Type*} [Field I] [DecidableEq I] {m q d : ℕ} {g c : Iˣ}

/-- Locate an element in the ordered power list of the small field. -/
def powerIndex (d : ℕ) (g : Iˣ) (x : I) : ℕ :=
  ((List.range d).find? fun i => decide ((g : I)^i = x)).getD 0

/-- Compute one matrix character value without taking logarithms in any
extension field. -/
def characterAt (m q d : ℕ) (g : Iˣ) (x : I) : ZMod m :=
  if x = 0 then 0 else ((q : ZMod m)^(d-1)) ^ powerIndex d g x

variable [Fintype I]

theorem powerIndex_correct (hI : Fintype.card I = d+1) (hg : orderOf g = d)
    {x : I} (hx : x ≠ 0) : powerIndex d g x < d ∧ (g : I) ^ powerIndex d g x = x := by
  have hd : 0 < d := by have := Fintype.one_lt_card (α := I); omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hprim : IsPrimitiveRoot (g : I) d :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hg)
  have hm : x^d = 1 := by simpa [hI] using FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨i,hi,he⟩ := hprim.eq_pow_of_pow_eq_one hm
  let test := fun i : ℕ => decide ((g : I)^i = x)
  have hf : ((List.range d).find? test).isSome = true :=
    List.find?_isSome.mpr ⟨i,List.mem_range.mpr hi,decide_eq_true he⟩
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hf
  unfold test at hr
  rw [powerIndex,hr,Option.getD_some]
  have hh := List.find?_some hr
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hr),
    of_decide_eq_true hh⟩

theorem Data.characterAt_eq (D : Data m q d g c) (x : I) :
    characterAt m q d g x = D.χ x := by
  have hd : 0 < d := by
    have := Fintype.one_lt_card (α := I)
    have := D.card
    omega
  have hv : (q : ZMod m)^(d-1) = D.χ (g : I) := by
    apply D.unit_q.mul_right_cancel
    rw [D.char_eq,D.sign_eq,← pow_succ,Nat.sub_add_cancel hd]
  by_cases hx : x = 0
  · rw [characterAt,if_pos hx,hx,map_zero]
  rw [characterAt,if_neg hx,hv,← map_pow,(powerIndex_correct D.card D.gen hx).2]

/-- Multiplicativity and the two boundary values follow from the global
character theorem. No choice function is used to evaluate the map. -/
def character (h : Nonempty (Data m q d g c)) : I →*₀ ZMod m where
  toFun := characterAt m q d g
  map_zero' := by obtain ⟨D⟩ := h; rw [D.characterAt_eq,map_zero]
  map_one' := by obtain ⟨D⟩ := h; rw [D.characterAt_eq,map_one]
  map_mul' := by
    obtain ⟨D⟩ := h
    intro x y
    rw [D.characterAt_eq,D.characterAt_eq,D.characterAt_eq,map_mul]

theorem Data.character_eq (D : Data m q d g c) (h : Nonempty (Data m q d g c)) :
    character h = D.χ :=
  MonoidWithZeroHom.ext D.characterAt_eq

/-- Construct all computational fields of the relation matrix coefficients.
The input is a proposition, so it does not carry a hidden table. -/
def buildData (h : Nonempty (Data m q d g c)) : Data m q d g c where
  ε := (q : ZMod m)^d
  χ := character h
  sign_eq := rfl
  char_eq := by
    obtain ⟨D⟩ := h
    rw [D.character_eq,D.char_eq,D.sign_eq]
  sign_sq := by obtain ⟨D⟩ := h; rw [← D.sign_eq,D.sign_sq]
  square := by obtain ⟨D⟩ := h; rw [D.character_eq,← D.sign_eq,D.square]
  unit_const := by obtain ⟨D⟩ := h; exact D.unit_const
  unit_q := by obtain ⟨D⟩ := h; exact D.unit_q
  sum_char := by obtain ⟨D⟩ := h; rw [D.character_eq]; exact D.sum_char
  sum_sq := by obtain ⟨D⟩ := h; rw [D.character_eq]; exact D.sum_sq
  card := by obtain ⟨D⟩ := h; exact D.card
  gen := by obtain ⟨D⟩ := h; exact D.gen

end BinaryKummer.Global
