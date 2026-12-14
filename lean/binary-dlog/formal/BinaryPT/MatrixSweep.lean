import BinaryPT.MatrixColumn

/-!
# Uniform elimination of cached rows

The left fold holds a moving pivot and a reversed list of completed
columns. One reversal recovers exactly the output order of the recursive
sweep. The outer fold materializes one row per update.
-/

namespace BinaryPT.CachedMatrix

open BinaryLog.Linear
open BinaryCircle.Stream

section Sweep

variable {m : ℕ} {C : Type}

def advance (row : Column m C) (s : Column m C × List (Column m C)) (v : Column m C) :
    Column m C × List (Column m C) :=
  let p := Cached.pair row s.1 v
  (p.1, p.2 :: s.2)

theorem foldl_advance (row u : Column m C) (vs acc : List (Column m C)) :
    vs.foldl (advance row) (u, acc) =
      ((Cached.sweep row u vs).1, (Cached.sweep row u vs).2.reverse ++ acc) := by
  induction vs generalizing u acc with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, advance, Cached.sweep]
    simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem width_advance [Pack C] [NeZero m] (row u : Column m C) (vs : List (Column m C)) (n : ℕ) :
    (encode ((vs.take n).foldl (advance row) (u, []))).width ≤
      capacity m (encode u).width + (vs.length * (capacity m (encode u).width + 1) + 1) + 1 := by
  obtain ⟨hp, hl, hv⟩ := sweep_shape row u (vs.take n)
  rw [foldl_advance, List.append_nil, width_encode_prod]
  dsimp only
  rw [width_encode_reverse]
  apply Nat.succ_le_succ
  apply Nat.add_le_add (width_column _ (hp.trans (labels_le u)))
  refine (width_encode_list_le _ (fun v h => width_column v ((hv v h).trans (labels_le u)))).trans ?_
  rw [hl, List.length_take]
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (min_le_right _ _))

end Sweep

variable {I : Type} {X : I → Tree} {m : I → ℕ} [∀ i, NeZero (m i)]
  {C : I → Type} [∀ i, Pack (C i)] {cs : ∀ i, List (C i)}
  {row u : ∀ i, Column (m i) (C i)} {vs : ∀ i, List (Column (m i) (C i))}

theorem sweepP (hm : P X m) (hr : P X row) (hu : P X u) (hvs : P X vs) :
    P X (fun i => Cached.sweep (row i) (u i) (vs i)) := by
  have h : P X (fun i => (vs i).foldl (advance (row i)) (u i, [])) := by
    apply hvs.foldl (hu.pair P.nil)
    · intro J Y σ hs s v ht hv
      have hp := pairP (hm.pull hs) (hr.pull hs) ht.fst hv
      exact hp.fst.pair (hp.snd.cons ht.snd)
    · have hc := small_capacity hm hu.width
      obtain ⟨k, hk⟩ := (hc.add (hvs.length_small.mul hc.succ).succ).succ
      exact ⟨k, fun i j _ => (width_advance _ _ _ _).trans (hk i)⟩
  exact (h.fst.pair h.snd.reverse).congr fun _ => by
    simp only [foldl_advance, List.append_nil, List.reverse_reverse]

theorem clearP (hm : P X m) (hr : P X row) (hvs : P X vs) :
    P X (fun i => Cached.clear (row i) (vs i)) := by
  apply hvs.listCases
  · intro J Y σ _ he
    exact (P.nil (A := fun j => Column (m (σ j)) (C (σ j)))).congr fun j => by
      rw [he j, Cached.clear]
  · intro J Y σ h u us he hu hus
    have hn := hm.pull h
    have hrow := hr.pull h
    have ht := sweepP hn hrow hu hus
    have ha := strideP hn (dotP hn hrow ht.fst)
    exact ((combineP hn ha hn.zzero ht.fst ht.fst).cons ht.snd).congr fun j => by
      rw [he j, Cached.clear]

theorem updateP {r : ∀ i, Vec (m i) (C i)} (hm : P X m) (hcs : P X cs)
    (hr : PF X r) (hvs : P X vs) :
    P X (fun i => Cached.update (cs i) (r i) (vs i)) := by
  have hrow := saveP hcs hr
  exact (activeP hm hrow hvs).bite (clearP hm hrow hvs) hvs

/-- Starting from the identity columns, a single uniform program computes
all output columns for any supplied sequence of row labels. -/
theorem processP [∀ i, FaithfulPack (C i)] [∀ i, DecidableEq (C i)]
    {R : I → Type} [∀ i, Pack (R i)] {rs : ∀ i, List (R i)}
    {f : ∀ i, R i → Vec (m i) (C i)}
    (hm : P X m) (hf : PF₂ X f) (hrs : P X rs) (hcs : P X cs) :
    P X (fun i => Cached.process (f i) (cs i) (standard (m i) (cs i)) (rs i)) := by
  unfold Cached.process
  apply hrs.foldl (standardP hm hcs)
  · intro J Y σ h vs r hvs hr
    refine updateP (hm.pull h) (hcs.pull h) ?_ hvs
    intro L Z τ g c hc
    exact hf (h.trans g) (hr.pull g) hc
  · obtain ⟨k, hk⟩ := (hcs.length_small.mul (small_capacity hm hcs.width).succ).succ
    exact ⟨k, fun i j _ => (width_process (f i) (cs i) ((rs i).take j)).trans (hk i)⟩

end BinaryPT.CachedMatrix
