import BinaryPT.ListMap
import BinaryPT.Range

/-!
# Pairwise and indexed list maps

Zipping reads only the common prefix of two lists. The offset of an
indexed list can grow arbitrarily large subject to its bit-length bound.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A B C : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, Pack (C i)]
  {xs : ∀ i, List (A i)} {ys : ∀ i, List (B i)}

theorem zip (hxs : P X xs) (hys : P X ys) :
    P X (fun i => (xs i).zip (ys i)) := by
  let entry (i : I) (k : Fin (min (xs i).length (ys i).length)) :=
    ((xs i)[k.val]'(lt_min_iff.mp k.isLt).1, (ys i)[k.val]'(lt_min_iff.mp k.isLt).2)
  refine ((hxs.length.nmin hys.length).ofFn
    (hxs.length_small.min_left _) (f := entry) ?_).congr ?_
  · intro J Y σ h k hk
    exact ((hxs.pull h).getElem hk.finVal fun j => (lt_min_iff.mp (k j).isLt).1).pair
      ((hys.pull h).getElem hk.finVal fun j => (lt_min_iff.mp (k j).isLt).2)
  · intro i
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_zip])
    intro k hk hk'
    rw [List.getElem_ofFn, List.getElem_zip]

theorem zipWith_of_mem {f : ∀ i, A i → B i → C i} (hxs : P X xs) (hys : P X ys)
    (hf : PFOnList X (fun i => (xs i).zip (ys i)) (fun i => Function.uncurry (f i))) :
    P X (fun i => (xs i).zipWith (f i) (ys i)) :=
  ((hxs.zip hys).map hf).congr fun _ => List.map_uncurry_zip_eq_zipWith

theorem zipWith {f : ∀ i, A i → B i → C i} (hxs : P X xs) (hys : P X ys) (hf : PF₂ X f) :
    P X (fun i => (xs i).zipWith (f i) (ys i)) := by
  apply hxs.zipWith_of_mem hys
  intro J Y σ h xy _ hxy
  exact hf h hxy.fst hxy.snd

theorem unzip {xys : ∀ i, List (A i × B i)} (h : P X xys) :
    P X (fun i => (xys i).unzip) := by
  have hfst := h.map (f := fun _ => Prod.fst) (fun {_ _ _} _ {_} _ hx => hx.fst)
  have hsnd := h.map (f := fun _ => Prod.snd) (fun {_ _ _} _ {_} _ hx => hx.snd)
  exact (hfst.pair hsnd).congr fun _ => List.unzip_eq_map.symm

theorem zipIdxFrom {n : I → ℕ} (hxs : P X xs) (hn : P X n) :
    P X (fun i => (xs i).zipIdx (n i)) :=
  (hxs.zip (hn.range' hxs.length hxs.length_small)).congr fun _ => List.zipIdx_eq_zip_range'.symm

theorem zipIdx (hxs : P X xs) : P X (fun i => (xs i).zipIdx) :=
  hxs.zipIdxFrom (P.const X 0)

theorem mapIdx {f : ∀ i, ℕ → A i → B i} (hxs : P X xs) (hf : PF₂ X f) :
    P X (fun i => (xs i).mapIdx (f i)) := by
  refine (hxs.zipIdx.map (f := fun i p => f i p.2 p.1) ?_).congr ?_
  · intro J Y σ h p _ hp
    exact hf h hp.snd hp.fst
  · intro i
    rw [List.mapIdx_eq_zipIdx_map]

theorem mapFinIdx {f : ∀ i, (k : ℕ) → A i → k < (xs i).length → B i} (hxs : P X xs)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {k : J → ℕ} (hk : ∀ j, k j < (xs (σ j)).length), P Y k →
        P Y (fun j => (xs (σ j))[k j]'(hk j)) →
        P Y (fun j => f (σ j) (k j) ((xs (σ j))[k j]'(hk j)) (hk j))) :
    P X (fun i => (xs i).mapFinIdx (f i)) := by
  refine (hxs.length.ofFn hxs.length_small
    (f := fun i k => f i k.val ((xs i)[k.val]) k.isLt) ?_).congr ?_
  · intro J Y σ h k hk
    exact hf h (fun j => (k j).isLt) hk.finVal ((hxs.pull h).listGet hk)
  · exact fun _ => List.mapFinIdx_eq_ofFn.symm

end BinaryPT.P
