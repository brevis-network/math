import BinaryPT.ListBasic
import Mathlib.Data.List.FinRange

/-!
# Polynomially bounded enumerations

A uniform program on bounded inputs gives a common width bound on all
its outputs. For a finite table, evaluating the entries in descending
index order then prepending each one constructs the requested list.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {n : I → ℕ}
  {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]

/-- A bound for the image of a uniform function, including when the domain
has no elements on some inputs. -/
theorem PF.width_of_bounded {f : ∀ i, A i → B i} (hf : PF X f) (ha : Bounded X A) :
    ∃ k : ℕ, ∀ i a, (encode (f i a)).width ≤ ((X i).width + 2)^k := by
  let J := Σ i, A i
  let Z : J → Tree := fun t => X t.1
  let Y : J → Tree := fun t => .pair (Z t) (encode t.2)
  have hsub : Sub X Y (fun t => t.1) := (P.input Y).left
  have hx : P Y (fun t => t.2) := (P.input Y).right
  obtain ⟨k, hk⟩ := (hf hsub hx).width
  obtain ⟨d, hd⟩ := ha
  have sw : Small Z (fun t => (encode t.2).width) := ⟨d, fun t => hd t.1 t.2⟩
  obtain ⟨e, he⟩ := ((Small.width Z).add sw).succ.cap k
  exact ⟨e, fun i a => (hk ⟨i, a⟩).trans (he ⟨i, a⟩)⟩

variable {f : ∀ i, Fin (n i) → A i}

theorem PF.ofFn_width (hf : PF X f) (hs : Small X n) :
    Small X (fun i => (encode (List.ofFn (f i))).width) := by
  obtain ⟨k, hk⟩ := hf.width_of_bounded (Bounded.fin_of_size hs.size)
  apply (hs.mul ((Small.width X).cap k).succ).succ.mono
  intro i
  have h := width_encode_list_le (List.ofFn (f i)) (w := ((X i).width + 2)^k) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hk i j)
  rw [List.length_ofFn] at h
  exact h

namespace P

private theorem ofFn_step {m j : ℕ} {α : Type} (g : Fin m → α) (hj : j < m) :
    g ⟨m - (j+1), by omega⟩ :: (List.ofFn g).drop (m - j) =
      (List.ofFn g).drop (m - (j+1)) := by
  have h : m - (j+1) < (List.ofFn g).length := by rw [List.length_ofFn]; omega
  rw [List.drop_eq_getElem_cons h, List.getElem_ofFn, show m - (j+1) + 1 = m - j by omega]

/-- Build a finite table using only its length and a program for its entries. -/
theorem ofFn (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => List.ofFn (f i)) := by
  let st (i : I) (j : ℕ) := (List.ofFn (f i)).drop (n i - j)
  refine (hn.loop hs st ?_ ?_ ?_).congr ?_
  · obtain ⟨k, hk⟩ := hf.ofFn_width hs
    exact ⟨k, fun i _ _ => (width_encode_drop_le _ _).trans (hk i)⟩
  · refine (nil (X := X) (A := A)).congr ?_
    intro i
    exact (List.drop_eq_nil_of_le (List.length_ofFn.le)).symm
  · intro J Y σ h j hj hp hst
    have hk := (hn.pull h).nsub hp.succ
    have hlt (t : J) : n (σ t) - (j t + 1) < n (σ t) := by have := hj t; omega
    exact ((hf h (hk.finMk hlt)).cons hst).congr fun t => ofFn_step _ (hj t)
  · intro i
    simp only [st, Nat.sub_self, List.drop_zero]

/-- Tabulate a natural-indexed function. Its program is needed only on
the indices strictly below the requested length. -/
theorem tabulate {g : ∀ i, ℕ → A i} (hn : P X n) (hs : Small X n)
    (hg : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j → P Y (fun t => g (σ t) (j t))) :
    P X (fun i => (List.range (n i)).map (g i)) := by
  refine (hn.ofFn hs (f := fun i k => g i k.val) ?_).congr ?_
  · intro J Y σ h j hj
    exact hg h (j := fun t => (j t).val) (fun t => (j t).isLt) hj.finVal
  · intro i
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem range (hn : P X n) (hs : Small X n) : P X (fun i => List.range (n i)) :=
  (hn.tabulate hs (g := fun _ => id) (fun {_ _ _} _ {_} _ hj => hj)).congr fun _ =>
    List.map_id _

theorem finRange (hn : P X n) (hs : Small X n) : P X (fun i => List.finRange (n i)) :=
  hn.ofFn hs (f := fun _ => id) (fun {_ _ _} _ {_} hx => hx)

/-- The starting point and stride need only have polynomial bit lengths. -/
theorem range'_step {a step : I → ℕ} (ha : P X a) (hn : P X n) (hs : Small X n)
    (hstep : P X step) : P X (fun i => List.range' (a i) (n i) (step i)) := by
  refine (hn.ofFn hs (f := fun i k => a i + step i * k.val) ?_).congr ?_
  · intro J Y σ h j hj
    exact (ha.pull h).nadd ((hstep.pull h).nmul hj.finVal)
  · intro i
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_ofFn, List.getElem_range']

theorem range' {a : I → ℕ} (ha : P X a) (hn : P X n) (hs : Small X n) :
    P X (fun i => List.range' (a i) (n i)) :=
  ha.range'_step hn hs (P.const X 1)

theorem replicate {x : ∀ i, A i} (hn : P X n) (hs : Small X n) (hx : P X x) :
    P X (fun i => List.replicate (n i) (x i)) :=
  (hn.ofFn hs (f := fun i _ => x i) (fun {_ _ _} h {_} _ => hx.pull h)).congr fun _ =>
    List.ofFn_const _ _

/-- Access any valid index of a computed table, even under a change of input. -/
theorem ofFn_entries (ht : P X (fun i => List.ofFn (f i))) : PF X f := by
  intro J Y σ h j hj
  have hlt (t : J) : (j t).val < (List.ofFn (f (σ t))).length := by
    rw [List.length_ofFn]
    exact (j t).isLt
  exact ((ht.pull h).getElem hj.finVal hlt).congr fun t => List.getElem_ofFn (hlt t)

/-- A finite table is computable exactly when its length is computable and
polynomially bounded, and one program computes each entry from its index. -/
theorem ofFn_iff :
    P X (fun i => List.ofFn (f i)) ↔ P X n ∧ Small X n ∧ PF X f := by
  constructor
  · intro ht
    exact ⟨ht.length.congr fun _ => List.length_ofFn,
      ht.length_small.congr fun _ => List.length_ofFn, ht.ofFn_entries⟩
  · rintro ⟨hn, hs, hf⟩
    exact hn.ofFn hs hf

end P
end BinaryPT
