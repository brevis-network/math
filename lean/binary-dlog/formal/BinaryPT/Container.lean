import BinaryPT.Pack
import BinaryPT.Basic

/-!
# Containers with uniform encodings

A case split restricts the input family to the chosen constructor. Its
payload is computable there, even when the other branch has an empty
payload type. In particular, projections need no default inhabitants.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree}
  {A B C : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, Pack (C i)]
  {x : ∀ i, A i} {y : ∀ i, B i} {z : ∀ i, C i}

namespace P

theorem unit (X : I → Tree) : P X (fun _ => ()) := P.const X ()

theorem boolToNat {b : I → Bool} (hb : P X b) : P X (fun i => (b i).toNat) := hb

theorem subtypeMk {p : ∀ i, A i → Prop} (hx : P X x) (h : ∀ i, p i (x i)) :
    P X (fun i => (⟨x i, h i⟩ : Subtype (p i))) := hx

theorem subtypeVal {p : ∀ i, A i → Prop} {u : ∀ i, Subtype (p i)} (hu : P X u) :
    P X (fun i => (u i).val) := hu

theorem finMk {n v : I → ℕ} (hv : P X v) (h : ∀ i, v i < n i) :
    P X (fun i => (⟨v i, h i⟩ : Fin (n i))) := hv

theorem finVal {n : I → ℕ} {u : ∀ i, Fin (n i)} (hu : P X u) :
    P X (fun i => (u i).val) := hu

theorem boolCases {b : I → Bool} (hb : P X b)
    (ht : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, b (σ j) = true) → P Y (fun j => z (σ j)))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, b (σ j) = false) → P Y (fun j => z (σ j))) :
    P X z := by
  apply hb.branch
  · exact ht (.reindex X Subtype.val) (fun j => j.property)
  · exact hf (.reindex X Subtype.val) (fun j => j.property)

section Option

variable {o : ∀ i, Option (A i)}

theorem none (X : I → Tree) (A : I → Type) [∀ i, Pack (A i)] :
    P X (fun i => (Option.none : Option (A i))) :=
  P.const X (Tree.num 0)

theorem some (hx : P X x) : P X (fun i => Option.some (x i)) :=
  hx.raw.treePair (P.const X (Tree.num 0))

theorem isSome (ho : P X o) : P X (fun i => (o i).isSome) :=
  ho.raw.isPair.congr fun i => by cases o i <;> rfl

theorem isNone (ho : P X o) : P X (fun i => (o i).isNone) :=
  ho.isSome.bnot.congr fun i => by cases o i <;> rfl

theorem get (ho : P X o) (h : ∀ i, (o i).isSome = true) :
    P X (fun i => (o i).get (h i)) :=
  ho.raw.left.of_encode fun i =>
    congrArg (fun a => (encode a).left) (Option.some_get (h i)).symm

theorem optionCases (ho : P X o)
    (hn : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, o (σ j) = Option.none) → P Y (fun j => z (σ j)))
    (hs : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)}, (∀ j, o (σ j) = Option.some (a j)) →
        P Y a → P Y (fun j => z (σ j))) :
    P X z := by
  apply ho.isSome.boolCases
  · intro J Y σ h hsome
    exact hs h (fun j => (Option.some_get (hsome j)).symm) ((ho.pull h).get hsome)
  · intro J Y σ h hnone
    exact hn h fun j => Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hnone j))

theorem getD (ho : P X o) (hd : P X x) : P X (fun i => (o i).getD (x i)) := by
  apply ho.optionCases
  · intro J Y σ h hn
    exact (hd.pull h).congr fun j => by rw [hn j, Option.getD_none]
  · intro J Y σ h a hs ha
    exact ha.congr fun j => by rw [hs j, Option.getD_some]

theorem optionElim {f : ∀ i, A i → B i} (ho : P X o) (hd : P X y) (hf : PF X f) :
    P X (fun i => (o i).elim (y i) (f i)) := by
  apply ho.optionCases
  · intro J Y σ h hn
    exact (hd.pull h).congr fun j => by rw [hn j]; rfl
  · intro J Y σ h a hs ha
    exact (hf h ha).congr fun j => by rw [hs j]; rfl

theorem optionBind {f : ∀ i, A i → Option (B i)} (ho : P X o) (hf : PF X f) :
    P X (fun i => (o i).bind (f i)) :=
  (ho.optionElim (P.none X B) hf).congr fun i => by cases o i <;> rfl

theorem optionMap {f : ∀ i, A i → B i} (ho : P X o) (hf : PF X f) :
    P X (fun i => (o i).map (f i)) := by
  have h : PF X (fun i => Option.some ∘ f i) := fun {_ _ _} hs {_} ha => (hf hs ha).some
  exact (ho.optionBind h).congr fun _ => Option.map_eq_bind.symm

end Option

section Sum

variable {s : ∀ i, A i ⊕ B i}

theorem inl (hx : P X x) : P X (fun i => (Sum.inl (x i) : A i ⊕ B i)) :=
  (P.const X (Tree.num 0)).treePair hx.raw

theorem inr (hy : P X y) : P X (fun i => (Sum.inr (y i) : A i ⊕ B i)) :=
  (P.const X (Tree.num 1)).treePair hy.raw

theorem isRight (hs : P X s) : P X (fun i => (s i).isRight) :=
  hs.raw.left.of_encode fun i => by cases s i <;> rfl

theorem isLeft (hs : P X s) : P X (fun i => (s i).isLeft) :=
  hs.isRight.bnot.congr fun i => by cases s i <;> rfl

theorem getLeft (hs : P X s) (h : ∀ i, (s i).isLeft = true) :
    P X (fun i => (s i).getLeft (h i)) :=
  hs.raw.right.of_encode fun i =>
    congrArg (fun a => (encode a).right) ((s i).inl_getLeft (h i)).symm

theorem getRight (hs : P X s) (h : ∀ i, (s i).isRight = true) :
    P X (fun i => (s i).getRight (h i)) :=
  hs.raw.right.of_encode fun i =>
    congrArg (fun a => (encode a).right) ((s i).inr_getRight (h i)).symm

theorem sumCases (hs : P X s)
    (hl : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)}, (∀ j, s (σ j) = Sum.inl (a j)) →
        P Y a → P Y (fun j => z (σ j)))
    (hr : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {b : ∀ j, B (σ j)}, (∀ j, s (σ j) = Sum.inr (b j)) →
        P Y b → P Y (fun j => z (σ j))) :
    P X z := by
  apply hs.isLeft.boolCases
  · intro J Y σ h hleft
    exact hl h (fun j => ((s (σ j)).inl_getLeft (hleft j)).symm) ((hs.pull h).getLeft hleft)
  · intro J Y σ h hleft
    have hright := fun j => Sum.isLeft_eq_false.mp (hleft j)
    exact hr h (fun j => ((s (σ j)).inr_getRight (hright j)).symm) ((hs.pull h).getRight hright)

theorem getLeft? (hs : P X s) : P X (fun i => (s i).getLeft?) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact ha.some.congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact (P.none Y (fun j => A (σ j))).congr fun j => by rw [hr j]; rfl

theorem getRight? (hs : P X s) : P X (fun i => (s i).getRight?) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact (P.none Y (fun j => B (σ j))).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact hb.some.congr fun j => by rw [hr j]; rfl

theorem sumElim {f : ∀ i, A i → C i} {g : ∀ i, B i → C i}
    (hs : P X s) (hf : PF X f) (hg : PF X g) :
    P X (fun i => Sum.elim (f i) (g i) (s i)) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact (hf h ha).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact (hg h hb).congr fun j => by rw [hr j]; rfl

theorem sumMap {D : I → Type} [∀ i, Pack (D i)] {f : ∀ i, A i → C i} {g : ∀ i, B i → D i}
    (hs : P X s) (hf : PF X f) (hg : PF X g) :
    P X (fun i => Sum.map (f i) (g i) (s i)) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact ((hf h ha).inl (B := fun j => D (σ j))).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact ((hg h hb).inr (A := fun j => C (σ j))).congr fun j => by rw [hr j]; rfl

end Sum

end P

namespace Bounded

theorem of_small {w : I → ℕ} (hw : Small X w) (h : ∀ i (a : A i), (encode a).width ≤ w i) :
    Bounded X A := by
  obtain ⟨k, hk⟩ := hw
  exact ⟨k, fun i a => (h i a).trans (hk i)⟩

/-- A fixed finite alphabet has a constant width bound, including the
empty alphabet. No enumeration is performed by the program. -/
theorem finite (X : I → Tree) (α : Type) [Pack α] [Finite α] :
    Bounded X (fun _ => α) := by
  obtain ⟨w, hw⟩ := (Set.finite_range (fun a : α => (encode a).width)).bddAbove
  exact of_small (Small.const X w) fun _ a => hw ⟨a, rfl⟩

theorem unit (X : I → Tree) : Bounded X (fun _ => Unit) :=
  of_small (Small.const X 1) (fun _ _ => le_rfl)

theorem bool (X : I → Tree) : Bounded X (fun _ => Bool) :=
  of_small (Small.const X 2) fun _ b => by cases b <;> decide

theorem fin_of_size {n : I → ℕ} (hn : Small X (fun i => (n i).size)) :
    Bounded X (fun i => Fin (n i)) :=
  of_small hn.succ fun _ a => Nat.succ_le_succ (Nat.size_le_size a.isLt.le)

theorem fin {n : I → ℕ} (hn : P X n) : Bounded X (fun i => Fin (n i)) :=
  fin_of_size hn.bitSize

theorem subtype (ha : Bounded X A) (p : ∀ i, A i → Prop) :
    Bounded X (fun i => Subtype (p i)) := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, fun i a => hk i a.val⟩

theorem prod (ha : Bounded X A) (hb : Bounded X B) :
    Bounded X (fun i => A i × B i) := by
  obtain ⟨a, h₁⟩ := ha
  obtain ⟨b, h₂⟩ := hb
  apply of_small (((Small.width X).cap a).add ((Small.width X).cap b)).succ
  exact fun i v => Nat.succ_le_succ (Nat.add_le_add (h₁ i v.1) (h₂ i v.2))

theorem option (ha : Bounded X A) : Bounded X (fun i => Option (A i)) := by
  obtain ⟨a, h⟩ := ha
  apply of_small (((Small.width X).cap a).add (Small.const X 2))
  intro i x
  cases x with
  | none => rw [width_encode_none]; omega
  | some v => rw [width_encode_some]; exact Nat.add_le_add_right (h i v) _

theorem sum (ha : Bounded X A) (hb : Bounded X B) :
    Bounded X (fun i => A i ⊕ B i) := by
  obtain ⟨a, h₁⟩ := ha
  obtain ⟨b, h₂⟩ := hb
  apply of_small ((((Small.width X).cap a).max ((Small.width X).cap b)).add (Small.const X 3))
  intro i x
  cases x with
  | inl v =>
    rw [width_encode_inl]
    exact Nat.add_le_add ((h₁ i v).trans (le_max_left _ _)) (by decide)
  | inr v =>
    rw [width_encode_inr]
    exact Nat.add_le_add_right ((h₂ i v).trans (le_max_right _ _)) _

/-- An upper bound on the number of entries is a numerical bound.
An upper bound on each entry concerns its binary width. -/
theorem list {n : I → ℕ} (ha : Bounded X A) (hn : Small X n) :
    Bounded X (fun i => {xs : List (A i) // xs.length ≤ n i}) := by
  obtain ⟨k, hk⟩ := ha
  apply of_small (hn.mul ((Small.width X).cap k).succ).succ
  intro i xs
  exact (width_encode_list_le xs.val (fun x _ => hk i x)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ xs.property))

end Bounded

end BinaryPT
