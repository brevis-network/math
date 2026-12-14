import BinaryPT.Loop
import BinaryPT.ListBasic
import BinaryPT.Nat

/-!
# Polynomial-time list folds

In a left fold the reachable accumulators are folds of prefixes, in a
right fold they are folds of suffixes. The step may use the input and
the current index as well as the accumulator and current list element.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {xs : ∀ i, List (A i)} {z : ∀ i, B i}

section Left

variable {f : ∀ i, B i → A i → B i}

/-- Left fold with a step program required only along the actual run. -/
theorem foldl_of_step (hxs : P X xs) (hz : P X z)
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ} (hj : ∀ t, j t < (xs (σ t)).length), P Y j →
        P Y (fun t => ((xs (σ t)).take (j t)).foldl (f (σ t)) (z (σ t))) →
        P Y (fun t => (xs (σ t))[j t]'(hj t)) →
        P Y (fun t => f (σ t) (((xs (σ t)).take (j t)).foldl (f (σ t)) (z (σ t)))
          ((xs (σ t))[j t]'(hj t))))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine (hxs.length.loop (A := fun i _ => B i) hxs.length_small
    (fun i j => ((xs i).take j).foldl (f i) (z i)) hw ?_ ?_).congr ?_
  · simpa only [List.take_zero, List.foldl_nil] using hz
  · intro J Y σ hs j hj hp hb
    refine (hstep hs hj hp hb ((hxs.pull hs).getElem hp hj)).congr ?_
    intro t
    rw [List.take_succ_eq_append_getElem (hj t), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  · intro i
    rw [List.take_length]

/-- The left-fold step need only work on elements of the current list. -/
theorem foldl_of_mem (hxs : P X xs) (hz : P X z)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {b : ∀ t, B (σ t)} {a : ∀ t, A (σ t)}, P Y b → P Y a →
        (∀ t, a t ∈ xs (σ t)) → P Y (fun t => f (σ t) (b t) (a t)))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine hxs.foldl_of_step hz ?_ hw
  intro J Y σ hs j hj _ hb ha
  exact hf hs hb ha fun t => List.getElem_mem (hj t)

/-- A polynomial step and a uniform width bound on all prefix folds suffice. -/
theorem foldl (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine hxs.foldl_of_mem hz ?_ hw
  intro J Y σ hs b a hb ha _
  exact hf hs hb ha

/-- A bounded accumulator type supplies the width bound for every prefix. -/
theorem foldl_bounded (hxs : P X xs) (hz : P X z) (hf : PF₂ X f) (hb : Bounded X B) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  obtain ⟨k, hk⟩ := hb
  exact hxs.foldl hz hf ⟨k, fun i _ _ => hk i _⟩

end Left

section Right

variable {f : ∀ i, A i → B i → B i}

/-- Right fold with a step program required only along the actual run.
The index supplied to the step counts from the start of the list. -/
theorem foldr_of_step (hxs : P X xs) (hz : P X z)
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ} (hj : ∀ t, j t < (xs (σ t)).length), P Y j →
        P Y (fun t => (xs (σ t))[j t]'(hj t)) →
        P Y (fun t => ((xs (σ t)).drop (j t + 1)).foldr (f (σ t)) (z (σ t))) →
        P Y (fun t => f (σ t) ((xs (σ t))[j t]'(hj t))
          (((xs (σ t)).drop (j t + 1)).foldr (f (σ t)) (z (σ t)))))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine (hxs.length.loop (A := fun i _ => B i) hxs.length_small
    (fun i j => ((xs i).drop ((xs i).length - j)).foldr (f i) (z i)) ?_ ?_ ?_).congr ?_
  · obtain ⟨k, hk⟩ := hw
    exact ⟨k, fun i j _ => hk i _ (Nat.sub_le _ j)⟩
  · simpa only [Nat.sub_zero, List.drop_length, List.foldr_nil] using hz
  · intro J Y σ hs j hj hp hb
    let n : J → ℕ := fun t => (xs (σ t)).length - (j t + 1)
    have hn : P Y n := (hxs.pull hs).length.nsub hp.succ
    have hlt (t : J) : n t < (xs (σ t)).length := by
      have := hj t
      unfold n
      omega
    have hacc : P Y (fun t => ((xs (σ t)).drop (n t + 1)).foldr (f (σ t)) (z (σ t))) := by
      refine hb.congr ?_
      intro t
      have he : n t + 1 = (xs (σ t)).length - j t := by
        have := hj t
        unfold n
        omega
      rw [he]
    refine (hstep hs hlt hn ((hxs.pull hs).getElem hn hlt) hacc).congr ?_
    intro t
    change _ = ((xs (σ t)).drop (n t)).foldr (f (σ t)) (z (σ t))
    rw [List.drop_eq_getElem_cons (hlt t), List.foldr_cons]
  · intro i
    rw [Nat.sub_self, List.drop_zero]

/-- The right-fold step need only work on elements of the current list. -/
theorem foldr_of_mem (hxs : P X xs) (hz : P X z)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ t, A (σ t)} {b : ∀ t, B (σ t)}, P Y a → P Y b →
        (∀ t, a t ∈ xs (σ t)) → P Y (fun t => f (σ t) (a t) (b t)))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine hxs.foldr_of_step hz ?_ hw
  intro J Y σ hs j hj _ ha hb
  exact hf hs ha hb fun t => List.getElem_mem (hj t)

/-- A polynomial step and a uniform width bound on all suffix folds suffice. -/
theorem foldr (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine hxs.foldr_of_mem hz ?_ hw
  intro J Y σ hs a b ha hb _
  exact hf hs ha hb

/-- A bounded accumulator type supplies the width bound for every suffix. -/
theorem foldr_bounded (hxs : P X xs) (hz : P X z) (hf : PF₂ X f) (hb : Bounded X B) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  obtain ⟨k, hk⟩ := hb
  exact hxs.foldr hz hf ⟨k, fun i _ _ => hk i _⟩

/-- A step can spend one extra unit of width per element, paid for by
the corresponding pair node in the list encoding. -/
theorem foldr_of_width_le (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∀ i a b, (encode (f i a b)).width ≤ (encode a).width + (encode b).width + 1) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  have bound (i : I) (ys : List (A i)) :
      (encode (ys.foldr (f i) (z i))).width ≤ (encode ys).width + (encode (z i)).width := by
    induction ys with
    | nil => exact Nat.le_add_left _ _
    | cons a ys ih =>
      rw [List.foldr_cons, width_encode_cons]
      apply (hw i a _).trans
      omega
  obtain ⟨k, hk⟩ := hxs.width.add hz.width
  refine hxs.foldr hz hf ⟨k, fun i j _ => (bound i _).trans ?_⟩
  exact (Nat.add_le_add_right (width_encode_drop_le (xs i) j) _).trans (hk i)

end Right

section Sum

variable [∀ i, Zero (A i)] [∀ i, Add (A i)]

theorem sum (hxs : P X xs) (hz : P X (fun i => (0 : A i)))
    (ha : PF₂ X (fun i (a b : A i) => a + b))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode ((xs i).drop j).sum).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).sum) :=
  hxs.foldr hz ha hw

theorem sum_bounded (hxs : P X xs) (hz : P X (fun i => (0 : A i)))
    (ha : PF₂ X (fun i (a b : A i) => a + b)) (hb : Bounded X A) :
    P X (fun i => (xs i).sum) :=
  hxs.foldr_bounded hz ha hb

end Sum

section Product

variable [∀ i, One (A i)] [∀ i, Mul (A i)]

theorem prod (hxs : P X xs) (ho : P X (fun i => (1 : A i)))
    (hm : PF₂ X (fun i (a b : A i) => a * b))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode ((xs i).drop j).prod).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).prod) :=
  hxs.foldr ho hm hw

theorem prod_bounded (hxs : P X xs) (ho : P X (fun i => (1 : A i)))
    (hm : PF₂ X (fun i (a b : A i) => a * b)) (hb : Bounded X A) :
    P X (fun i => (xs i).prod) :=
  hxs.foldr_bounded ho hm hb

end Product

end BinaryPT.P
