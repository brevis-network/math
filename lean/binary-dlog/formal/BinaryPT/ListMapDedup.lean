import BinaryPT.ListMap
import Mathlib.Data.List.Dedup

/-!
# Pairwise filtering and duplicate removal

Each accumulator is a sublist of the corresponding suffix. The test
therefore needs to run only on members of the original input list.
-/

namespace BinaryPT

theorem width_encode_sublist {α : Type} [Pack α] {xs ys : List α} (h : xs.Sublist ys) :
    (encode xs).width ≤ (encode ys).width := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [width_encode_cons]; omega
  | cons_cons a _ ih => rw [width_encode_cons, width_encode_cons]; omega

namespace P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {xs : ∀ i, List (A i)}

section

variable {r : ∀ i, A i → A i → Prop} [∀ i, DecidableRel (r i)]

theorem pwFilter_of_mem (hxs : P X xs)
    (hr : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {x y : ∀ j, A (σ j)}, (∀ j, x j ∈ xs (σ j)) → (∀ j, y j ∈ xs (σ j)) →
        P Y x → P Y y → P Y (fun j => decide (r (σ j) (x j) (y j)))) :
    P X (fun i => (xs i).pwFilter (r i)) := by
  let step (i : I) (x : A i) (acc : List (A i)) :=
    if ∀ y ∈ acc, r i x y then x :: acc else acc
  refine hxs.foldr_of_step (f := step) (nil (A := A)) ?_ ?_
  · intro J Y σ hs n hn _ hx ha
    let x (j : J) := (xs (σ j))[n j]'(hn j)
    let acc (j : J) := ((xs (σ j)).drop (n j + 1)).pwFilter (r (σ j))
    have hacc : P Y acc := ha
    have htest : PFOnList Y acc (fun j y => decide (r (σ j) (x j) y)) := by
      intro K Z τ ht y hym hy
      exact hr (hs.trans ht) (fun k => List.getElem_mem (hn (τ k)))
        (fun k => List.mem_of_mem_drop (List.pwFilter_subset _ (hym k))) (hx.pull ht) hy
    have hall : P Y (fun j => decide (∀ y ∈ acc j, r (σ j) (x j) y)) :=
      (hacc.all (p := fun j y => decide (r (σ j) (x j) y)) htest).congr fun _ => by
        rw [Bool.eq_iff_iff]
        simp
    exact hall.ite (hx.cons hacc) hacc
  · obtain ⟨k, hk⟩ := hxs.width
    refine ⟨k, fun i j _ => ?_⟩
    exact (width_encode_sublist (List.pwFilter_sublist (R := r i) ((xs i).drop j))).trans
      ((width_encode_drop_le _ _).trans (hk i))

theorem pwFilter (hxs : P X xs) (hr : PF₂ X (fun i x y => decide (r i x y))) :
    P X (fun i => (xs i).pwFilter (r i)) := by
  apply hxs.pwFilter_of_mem
  intro J Y σ h x y _ _ hx hy
  exact hr h hx hy

end

variable [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]

/-- Mathlib keeps the last occurrence of each value. -/
theorem dedup (hxs : P X xs) : P X (fun i => (xs i).dedup) := by
  apply hxs.pwFilter (r := fun _ x y => x ≠ y)
  intro J Y σ _ x y hx hy
  exact (hx.eq hy).bnot.congr fun _ => decide_not.symm

theorem nodup (hxs : P X xs) : P X (fun i => decide (xs i).Nodup) :=
  (hxs.dedup.eq hxs).congr fun _ => by simp [List.dedup_eq_self]

theorem mem {x : ∀ i, A i} (hx : P X x) (hxs : P X xs) :
    P X (fun i => decide (x i ∈ xs i)) := by
  refine (hxs.any (p := fun i y => decide (y = x i)) ?_).congr ?_
  · intro J Y σ h y _ hy
    exact hy.eq (hx.pull h)
  · intro i
    rw [Bool.eq_iff_iff]
    simp

end P

end BinaryPT
