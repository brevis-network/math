import BinaryPT.Basic
import BinaryPT.Pack

/-!
# Uniform bounds for list transformations

To bound a map, run the element program on the family of all pairs of
inputs and actual list members. The input list bounds the second
component, so the program gives one polynomial for every image element.
-/

namespace BinaryPT

section

variable {α : Type} [Pack α]

theorem width_encode_append (xs ys : List α) :
    (encode (xs ++ ys)).width + 1 = (encode xs).width + (encode ys).width := by
  simp only [width_encode_list, List.map_append, List.sum_append, List.length_append]
  omega

theorem width_encode_reverse (xs : List α) :
    (encode xs.reverse).width = (encode xs).width := by
  rw [width_encode_list, List.map_reverse, List.sum_reverse, List.length_reverse,
    width_encode_list xs]

theorem width_encode_flatten_le (xss : List (List α)) :
    (encode xss.flatten).width ≤ (encode xss).width := by
  induction xss with
  | nil => exact le_rfl
  | cons xs xss ih =>
    rw [List.flatten_cons, width_encode_cons]
    have := width_encode_append xs xss.flatten
    omega

theorem encode_list_map_val {p : α → Prop} (xs : List (Subtype p)) :
    encode (xs.map Subtype.val) = encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, encode_cons, encode_cons, encode_subtype, ih]

end

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {xs : ∀ i, List (A i)} {f : ∀ i, A i → B i}

/-- A uniform program for a function applied to members of the given lists. -/
abbrev PFOnList (X : I → Tree) (xs : ∀ i, List (A i)) (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)}, (∀ j, x j ∈ xs (σ j)) → P Y x →
      P Y (fun j => f (σ j) (x j))

theorem PF.onList (hf : PF X f) (xs : ∀ i, List (A i)) : PFOnList X xs f :=
  fun {_ _ _} h {_} _ hx => hf h hx

theorem PFOnList.pull {J : Type} {Y : J → Tree} {σ : J → I}
    (hf : PFOnList X xs f) (h : Sub X Y σ) :
    PFOnList Y (fun j => xs (σ j)) (fun j => f (σ j)) :=
  fun {_ _ _} h' {_} hm hx => hf (h.trans h') hm hx

theorem PFOnList.width (hf : PFOnList X xs f) (hxs : P X xs) :
    ∃ k : ℕ, ∀ i, ∀ x ∈ xs i, (encode (f i x)).width ≤ ((X i).width + 2)^k := by
  let J := Σ i, {x // x ∈ xs i}
  let x : ∀ t : J, A t.1 := fun t => t.2.val
  let Y : J → Tree := fun t => .pair (X t.1) (encode (x t))
  have h : Sub X Y (fun t => t.1) := (P.input Y).left
  have hx : P Y x := (P.input Y).right
  obtain ⟨k, hk⟩ := (hf h (x := x) (fun t => t.2.property) hx).width
  obtain ⟨d, hd⟩ := ((Small.width X).add hxs.width).succ.cap k
  refine ⟨d, fun i a ha => (hk ⟨i, a, ha⟩).trans (le_trans ?_ (hd i))⟩
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.succ_le_succ (Nat.add_le_add_left (width_encode_of_mem ha) _)) _) _

theorem PFOnList.map_width (hf : PFOnList X xs f) (hxs : P X xs) :
    Small X (fun i => (encode ((xs i).map (f i))).width) := by
  obtain ⟨k, hk⟩ := hf.width hxs
  have hlen : Small X (fun i => (xs i).length) := hxs.width.mono fun i => length_le_width_encode _
  apply (hlen.mul ((Small.width X).cap k).succ).succ.mono
  intro i
  rw [← List.length_map (f := f i)]
  apply width_encode_list_le
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hk i a ha

theorem P.attach (hxs : P X xs) : P X (fun i => (xs i).attach) := by
  apply hxs.of_encode
  intro i
  simpa only [List.attach_map_subtype_val] using encode_list_map_val (xs i).attach

theorem P.attachWith {p : ∀ i, A i → Prop} (hxs : P X xs)
    (h : ∀ i, ∀ x ∈ xs i, p i x) : P X (fun i => (xs i).attachWith (p i) (h i)) := by
  apply hxs.of_encode
  intro i
  have he : ((xs i).attachWith (p i) (h i)).map Subtype.val = xs i := by
    simpa only [List.map_id, id_eq] using List.attachWith_map_val (f := id) (h i)
  exact (congrArg encode he.symm).trans (encode_list_map_val _)

end BinaryPT
