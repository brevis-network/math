import BinaryPT.Loop
import BinaryPT.Nat
import BinaryPT.Pack
import BinaryPT.Container

/-!
# Lists with entries of arbitrary encoded width

The input list's encoded width provides a bound for computing its length.
An indexing operation subsequently walks at most the length of the list,
even when the requested index has exponentially large value.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {x : ∀ i, A i} {xs : ∀ i, List (A i)} {n : I → ℕ}

theorem nil : P X (fun i => ([] : List (A i))) :=
  (P.const X (0 : ℕ)).of_encode fun _ => rfl

theorem cons (hx : P X x) (hxs : P X xs) : P X (fun i => x i :: xs i) :=
  hx.pair hxs

theorem singleton (hx : P X x) : P X (fun i => [x i]) :=
  hx.cons nil

theorem tail (hxs : P X xs) : P X (fun i => (xs i).tail) :=
  hxs.raw.right.of_encode fun i => by cases xs i <;> rfl

theorem isEmpty (hxs : P X xs) : P X (fun i => (xs i).isEmpty) :=
  hxs.raw.isPair.bnot.congr fun i => by cases xs i <;> rfl

theorem head (hxs : P X xs) (hne : ∀ i, xs i ≠ []) :
    P X (fun i => (xs i).head (hne i)) :=
  hxs.raw.left.of_encode fun i =>
    congrArg (fun l => (encode l).left) (List.cons_head_tail (hne i)).symm

theorem head? (hxs : P X xs) : P X (fun i => (xs i).head?) := by
  have z := P.const X (Tree.num 0)
  exact (hxs.raw.isPair.bite (hxs.raw.left.treePair z) z).of_encode fun i => by
    cases xs i <;> rfl

theorem headD (hxs : P X xs) (hx : P X x) : P X (fun i => (xs i).headD (x i)) :=
  (hxs.head?.getD hx).congr fun _ => List.headD_eq_head?_getD.symm

/-- The nonempty branch receives the head and tail on its restricted input family. -/
theorem listCases {B : I → Type} [∀ i, Pack (B i)] {z : ∀ i, B i} (hxs : P X xs)
    (hn : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, xs (σ j) = []) → P Y (fun j => z (σ j)))
    (hc : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)} {l : ∀ j, List (A (σ j))}, (∀ j, xs (σ j) = a j :: l j) →
        P Y a → P Y l → P Y (fun j => z (σ j))) :
    P X z := by
  apply hxs.isEmpty.boolCases
  · intro J Y σ h he
    exact hn h fun j => List.isEmpty_iff.mp (he j)
  · intro J Y σ h he
    have hne := fun j => List.isEmpty_eq_false_iff.mp (he j)
    exact hc h (fun j => (List.cons_head_tail (hne j)).symm)
      ((hxs.pull h).head hne) (hxs.pull h).tail

theorem length_small (hxs : P X xs) : Small X (fun i => (xs i).length) :=
  hxs.width.mono fun i => length_le_width_encode (xs i)

private theorem width_drop_count_le {A : Type} [Pack A] (xs : List A) (j : ℕ) :
    (encode (xs.drop j)).width + min j xs.length ≤ (encode xs).width := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons, List.length_cons, width_encode_cons]
      have := ih j
      omega

private theorem width_state_le {A : Type} [Pack A] (xs : List A) (j : ℕ) :
    (encode (xs.drop j, min j xs.length)).width ≤ (encode xs).width + 2 := by
  rw [width_encode_prod, width_encode_nat]
  dsimp only
  have h : (min j xs.length).size ≤ min j xs.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have := width_drop_count_le xs j
  omega

private theorem count_step {A : Type} (xs : List A) (j : ℕ) :
    (if (xs.drop j).isEmpty then min j xs.length else j + 1) = min (j + 1) xs.length := by
  simp only [List.isEmpty_iff, List.drop_eq_nil_iff]
  split <;> omega

/-- Pop one entry per round. Once the list is empty the count stays fixed.
The state width never exceeds the original list's width plus two. -/
theorem length (hxs : P X xs) : P X (fun i => (xs i).length) := by
  let st (i : I) (j : ℕ) := ((xs i).drop j, min j (xs i).length)
  have result : P X (fun i => st i (encode (xs i)).width) := by
    refine hxs.widthCode.loop hxs.width st ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := hxs.width.add (Small.const X 2)
      exact ⟨k, fun i j _ => (width_state_le (xs i) j).trans (hk i)⟩
    · simpa only [st, List.drop_zero, Nat.zero_min] using hxs.pair (P.const X (0 : ℕ))
    · intro J Y σ _ j _ hj hs
      have count := hs.fst.isEmpty.bite hs.snd hj.succ
      exact (hs.fst.tail.pair count).congr fun t =>
        Prod.ext List.tail_drop (count_step (xs (σ t)) (j t))
  exact result.snd.congr fun i => Nat.min_eq_right (length_le_width_encode (xs i))

private theorem drop_min_length {A : Type} (xs : List A) (j : ℕ) :
    xs.drop (min j xs.length) = xs.drop j := by
  rcases le_total j xs.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

theorem drop (hxs : P X xs) (hn : P X n) : P X (fun i => (xs i).drop (n i)) := by
  let st (i : I) (j : ℕ) := (xs i).drop j
  have result : P X (fun i => st i (min (n i) (xs i).length)) := by
    refine (hn.nmin hxs.length).loop (hxs.length_small.min_right n) st ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := hxs.width
      exact ⟨k, fun i j _ => (width_encode_drop_le (xs i) j).trans (hk i)⟩
    · simpa only [st, List.drop_zero] using hxs
    · intro J Y σ _ j _ _ hs
      exact hs.tail.congr fun _ => List.tail_drop
  exact result.congr fun i => drop_min_length (xs i) (n i)

theorem get? (hxs : P X xs) (hn : P X n) : P X (fun i => (xs i)[n i]?) :=
  (hxs.drop hn).head?.congr fun _ => List.head?_drop

theorem listGetD (hxs : P X xs) (hn : P X n) (hx : P X x) :
    P X (fun i => (xs i).getD (n i) (x i)) :=
  ((hxs.get? hn).getD hx).congr fun _ => List.getD_eq_getElem?_getD.symm

theorem getElem (hxs : P X xs) (hn : P X n) (h : ∀ i, n i < (xs i).length) :
    P X (fun i => (xs i)[n i]'(h i)) :=
  (hxs.get? hn).raw.left.of_encode fun i => by
    rw [encode_tree, List.getElem?_eq_getElem (h i)]
    rfl

theorem listGet {j : ∀ i, Fin (xs i).length} (hxs : P X xs) (hj : P X j) :
    P X (fun i => (xs i).get (j i)) :=
  hxs.getElem hj.finVal fun i => (j i).isLt

end BinaryPT.P
