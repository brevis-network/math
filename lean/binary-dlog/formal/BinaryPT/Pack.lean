import BinaryPT.Types

/-!
# Injectivity and binary widths of the data encodings

The modulus and subtype predicates are parameters of the type. Their proofs
and values are absent from the tree. Injectivity is asserted within each
type, so no comparison needs to recover these parameters.
-/

namespace BinaryPT

variable {A B : Type} {n : ℕ}

@[simp] theorem encode_unit (u : Unit) : encode u = .num 0 := rfl
@[simp] theorem encode_int (z : ℤ) :
    encode z = .pair (.num (decide (z < 0)).toNat) (.num z.natAbs) := rfl

theorem encode_injective [Pack A] [FaithfulPack A] :
    Function.Injective (encode (A := A)) := FaithfulPack.inj

@[simp] theorem encode_inj [Pack A] [FaithfulPack A] {x y : A} :
    encode x = encode y ↔ x = y := encode_injective.eq_iff

instance : FaithfulPack Tree := ⟨Function.injective_id⟩
instance : FaithfulPack ℕ := ⟨fun _ _ h => Tree.num.inj h⟩
instance : FaithfulPack Unit := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance : FaithfulPack Bool where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack ℤ where
  inj := by
    intro x y h
    have hs : decide (x < 0) = decide (y < 0) := encode_injective (Tree.pair.inj h).1
    have hs' : x < 0 ↔ y < 0 := by simpa using hs
    have hm : x.natAbs = y.natAbs := Tree.num.inj (Tree.pair.inj h).2
    omega

instance : FaithfulPack (Fin n) := ⟨fun _ _ h => Fin.ext (Tree.num.inj h)⟩

instance [NeZero n] : FaithfulPack (ZMod n) :=
  ⟨fun _ _ h => ZMod.val_injective n (Tree.num.inj h)⟩

section

variable [Pack A] [FaithfulPack A] [Pack B] [FaithfulPack B]

instance : FaithfulPack (A × B) where
  inj := by
    intro x y h
    exact Prod.ext (encode_injective (Tree.pair.inj h).1) (encode_injective (Tree.pair.inj h).2)

instance : FaithfulPack (A ⊕ B) where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack (Option A) where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack (List A) where
  inj := by
    intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        obtain ⟨h₁, h₂⟩ := Tree.pair.inj h
        exact congrArg₂ List.cons (encode_injective h₁) (ih h₂)

instance {p : A → Prop} : FaithfulPack (Subtype p) :=
  ⟨fun _ _ h => Subtype.ext (encode_injective h)⟩

end

theorem width_encode_nat (a : ℕ) : (encode a).width = a.size + 1 := rfl

theorem width_encode_bool (b : Bool) : (encode b).width = b.toNat + 1 := by
  cases b <;> rfl

theorem width_encode_unit (u : Unit) : (encode u).width = 1 := rfl

theorem width_encode_int (z : ℤ) :
    (encode z).width = z.natAbs.size + (decide (z < 0)).toNat + 3 := by
  change (encode (decide (z < 0))).width + (encode z.natAbs).width + 1 = _
  rw [width_encode_bool, width_encode_nat]
  omega

theorem width_encode_fin (a : Fin n) : (encode a).width = a.val.size + 1 := rfl

theorem width_encode_zmod (a : ZMod n) : (encode a).width = a.val.size + 1 := rfl

variable [Pack A] [Pack B]

theorem width_encode_subtype {p : A → Prop} (a : Subtype p) :
    (encode a).width = (encode a.val).width := rfl

theorem width_encode_prod (p : A × B) :
    (encode p).width = (encode p.1).width + (encode p.2).width + 1 := rfl

theorem width_encode_inl (a : A) :
    (encode (Sum.inl a : A ⊕ B)).width = (encode a).width + 2 := by
  change 1 + (encode a).width + 1 = _
  omega

theorem width_encode_inr (b : B) :
    (encode (Sum.inr b : A ⊕ B)).width = (encode b).width + 3 := by
  change 2 + (encode b).width + 1 = _
  omega

theorem width_encode_none : (encode (none : Option A)).width = 1 := rfl

theorem width_encode_some (a : A) : (encode (some a)).width = (encode a).width + 2 := rfl

theorem width_encode_nil : (encode ([] : List A)).width = 1 := rfl

theorem width_encode_cons (x : A) (xs : List A) :
    (encode (x :: xs)).width = (encode x).width + (encode xs).width + 1 := rfl

theorem width_encode_list (xs : List A) :
    (encode xs).width = (xs.map fun x => (encode x).width).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [width_encode_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem length_le_width_encode (xs : List A) : xs.length ≤ (encode xs).width := by
  rw [width_encode_list]
  omega

theorem width_encode_of_mem {x : A} {xs : List A} (hx : x ∈ xs) :
    (encode x).width ≤ (encode xs).width := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [width_encode_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem width_encode_list_le (xs : List A) {w : ℕ}
    (h : ∀ x ∈ xs, (encode x).width ≤ w) :
    (encode xs).width ≤ xs.length * (w + 1) + 1 := by
  induction xs with
  | nil => simp only [width_encode_nil, List.length_nil, zero_mul, zero_add, le_refl]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [width_encode_cons, List.length_cons, Nat.succ_mul]
    omega

theorem width_encode_drop_le (xs : List A) (n : ℕ) :
    (encode (xs.drop n)).width ≤ (encode xs).width := by
  induction n generalizing xs with
  | zero => exact le_rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons, width_encode_cons]
      have := ih xs
      omega

end BinaryPT
