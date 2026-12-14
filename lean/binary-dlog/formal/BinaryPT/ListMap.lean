import BinaryPT.Fold
import BinaryPT.ListMapBound

/-!
# Polynomial-time list transformations

The map step can use both the original input and a list member.
Its uniform bound controls all suffixes accumulated during the fold.
Flattening also has a direct bound from the nested list encoding.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)] {xs : ∀ i, List (A i)}

theorem reverse (hxs : P X xs) : P X (fun i => (xs i).reverse) := by
  refine (hxs.foldl (f := fun _ acc x => x :: acc) (nil (A := A)) ?_ ?_).congr ?_
  · intro J Y σ _ acc x ha hx
    exact hx.cons ha
  · obtain ⟨k, hk⟩ := hxs.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [List.foldl_flip_cons_eq_append', List.append_nil, List.reverse_take]
    exact (width_encode_drop_le _ _).trans ((width_encode_reverse _).le.trans (hk i))
  · intro i
    rw [List.foldl_flip_cons_eq_append', List.append_nil]

theorem take {n : I → ℕ} (hxs : P X xs) (hn : P X n) :
    P X (fun i => (xs i).take (n i)) :=
  (hxs.reverse.drop (hxs.length.nsub hn)).reverse.congr fun _ => by
    rw [← List.reverse_take, List.reverse_reverse]

theorem dropLast (hxs : P X xs) : P X (fun i => (xs i).dropLast) :=
  hxs.reverse.tail.reverse.congr fun _ => by rw [List.tail_reverse, List.reverse_reverse]

theorem getLast? (hxs : P X xs) : P X (fun i => (xs i).getLast?) :=
  hxs.reverse.head?.congr fun _ => List.head?_reverse

theorem append {ys : ∀ i, List (A i)} (hxs : P X xs) (hys : P X ys) :
    P X (fun i => xs i ++ ys i) := by
  refine (hxs.foldr (f := fun _ => List.cons) hys ?_ ?_).congr ?_
  · intro J Y σ _ x acc hx ha
    exact hx.cons ha
  · obtain ⟨k, hk⟩ := hxs.width.add hys.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [List.foldr_cons_eq_append']
    have he := width_encode_append ((xs i).drop j) (ys i)
    exact (Nat.le_succ _).trans (he.le.trans
      ((Nat.add_le_add_right (width_encode_drop_le _ _) _).trans (hk i)))
  · exact fun _ => List.foldr_cons_eq_append'

/-- Map needs a program only for members of the given lists.
The output type may have unbounded width. -/
theorem map {f : ∀ i, A i → B i} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).map (f i)) := by
  refine (hxs.foldr_of_mem (f := fun i x acc => f i x :: acc) (nil (A := B)) ?_ ?_).congr ?_
  · intro J Y σ h x acc hx ha hm
    exact (hf h hm hx).cons ha
  · obtain ⟨k, hk⟩ := hf.map_width hxs
    refine ⟨k, fun i j _ => ?_⟩
    rw [← List.map_eq_foldr, List.map_drop]
    exact (width_encode_drop_le _ _).trans (hk i)
  · exact fun _ => List.map_eq_foldr.symm

theorem pmap {p : ∀ i, A i → Prop} {f : ∀ i x, p i x → B i}
    (hxs : P X xs) (h : ∀ i, ∀ x ∈ xs i, p i x)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {x : ∀ j, A (σ j)} (hm : ∀ j, x j ∈ xs (σ j)), P Y x →
        P Y (fun j => f (σ j) (x j) (h _ _ (hm j)))) :
    P X (fun i => (xs i).pmap (f i) (h i)) := by
  refine (hxs.attach.map (f := fun i x => f i x.val (h _ _ x.property)) ?_).congr ?_
  · intro J Y σ hs x _ hx
    exact hf hs (fun j => (x j).property) hx.subtypeVal
  · exact fun i => (List.pmap_eq_map_attach (h i)).symm

private theorem foldr_append_eq_flatten {α : Type} (xss : List (List α)) :
    xss.foldr (· ++ ·) [] = xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => rw [List.foldr_cons, ih, List.flatten_cons]

theorem flatten {xss : ∀ i, List (List (A i))} (hxss : P X xss) :
    P X (fun i => (xss i).flatten) := by
  refine (hxss.foldr (f := fun _ xs acc => xs ++ acc) (nil (A := A)) ?_ ?_).congr ?_
  · intro J Y σ _ ys acc hy ha
    exact hy.append ha
  · obtain ⟨k, hk⟩ := hxss.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [foldr_append_eq_flatten]
    exact (width_encode_flatten_le _).trans ((width_encode_drop_le _ _).trans (hk i))
  · exact fun _ => foldr_append_eq_flatten _

theorem flatMap {f : ∀ i, A i → List (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).flatMap (f i)) :=
  (hxs.map hf).flatten.congr fun _ => List.flatMap_def.symm

theorem product {ys : ∀ i, List (B i)} (hxs : P X xs) (hys : P X ys) :
    P X (fun i => (xs i).product (ys i)) := by
  refine hxs.flatMap (f := fun i x => (ys i).map (Prod.mk x)) ?_
  intro J Y σ hs x _ hx
  apply (hys.pull hs).map
  intro K Z τ ht y _ hy
  exact (hx.pull ht).pair hy

theorem optionToList {o : ∀ i, Option (A i)} (ho : P X o) : P X (fun i => (o i).toList) :=
  ho.of_encode fun i => by cases o i <;> rfl

theorem filterMap {f : ∀ i, A i → Option (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).filterMap (f i)) := by
  refine (hxs.flatMap (f := fun i x => (f i x).toList) ?_).congr ?_
  · intro J Y σ hs x hm hx
    exact (hf hs hm hx).optionToList
  · exact fun _ => (List.filterMap_eq_flatMap_toList _ _).symm

theorem findSome? {f : ∀ i, A i → Option (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).findSome? (f i)) :=
  (hxs.filterMap hf).head?.congr fun _ => List.head?_filterMap

variable {p : ∀ i, A i → Bool}

theorem filter (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).filter (p i)) := by
  refine (hxs.filterMap (f := fun i => Option.guard (p i)) ?_).congr ?_
  · intro J Y σ hs x hm hx
    exact (hp hs hm hx).bite hx.some (P.none Y (fun j => A (σ j)))
  · exact fun i => congrFun List.filterMap_eq_filter (xs i)

theorem find? (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).find? (p i)) :=
  (hxs.filter hp).head?.congr fun _ => List.head?_filter

theorem any (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).any (p i)) :=
  (hxs.find? hp).isSome.congr fun _ => List.isSome_find?

theorem all (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).all (p i)) := by
  refine (hxs.any (p := fun i x => !(p i x)) ?_).bnot.congr ?_
  · intro J Y σ hs x hm hx
    exact (hp hs hm hx).bnot
  · exact fun _ => List.all_eq_not_any_not.symm

theorem countP (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).countP (p i)) :=
  (hxs.filter hp).length.congr fun _ => List.countP_eq_length_filter.symm

end BinaryPT.P
