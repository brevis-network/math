import BinaryPT.Dense
import BinaryPT.DecodeSynthetic
import BinaryTwo.RootLists

/-!
# A polynomial-time traversal of the trace splitting tree

A level stores pairs of partial sums and residual polynomial lists in
left-to-right order. Processing one basis pair is a flat map over this
level. The sum of the degrees cannot increase, and it pays for both
children of every nonconstant node, including constant children.
-/

namespace BinaryPT.PField

open BinaryTwo BinaryTwo.Synthetic BinaryHecke.BinaryRoots

section Traversal

variable {F : Type} [Field F] [DecidableEq F]

private def children (m : ℕ) (v : F × F) (u : F × List F) : List (F × List F) :=
  if (Dense.top u.2).1 = 0 then [] else
    let g := RootLists.trace u.2 v.1 m
    [(u.1, Dense.gcd u.2 g), (u.1 + v.2, Dense.gcd u.2 (Dense.add g [-1]))]

private def advance (m : ℕ) (us : List (F × List F)) (v : F × F) :=
  us.flatMap (children m v)

private def candidates (m : ℕ) (vs : List (F × F)) (u : F × List F) :=
  (RootLists.split m vs u.2).1.map (u.1 + ·)

private theorem children_spec (m : ℕ) (v : F × F) (vs : List (F × F)) (u : F × List F) :
    (children m v u).flatMap (candidates m vs) = candidates m (v :: vs) u := by
  unfold children candidates
  rw [RootLists.split]
  split <;> simp [List.map_map, Function.comp_def, add_assoc]

private theorem advance_spec (m : ℕ) (vs : List (F × F)) (us : List (F × List F)) :
    (vs.foldl (advance m) us).flatMap (candidates m []) = us.flatMap (candidates m vs) := by
  induction vs generalizing us with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih, advance, List.flatMap_assoc]
    exact List.flatMap_congr fun u _ => children_spec m v vs u

private theorem traversal_spec (m : ℕ) (vs : List (F × F)) (f : List F) :
    (vs.foldl (advance m) [(0, f)]).flatMap (candidates m []) =
      (RootLists.split m vs f).1 := by
  rw [advance_spec]
  simp [candidates]

private def mass (us : List (F × List F)) : ℕ :=
  (us.map fun u => (Dense.top u.2).1).sum

open Polynomial in
private theorem gcd_degrees (f g : List F) (hf : (Dense.top f).1 ≠ 0) :
    (Dense.top (Dense.gcd f g)).1 +
      (Dense.top (Dense.gcd f (Dense.add g [-1]))).1 ≤ (Dense.top f).1 := by
  have hp : poly f ≠ 0 := by
    intro hz
    simp [Dense.top_spec, hz] at hf
  have hneg : poly ([-1] : List F) = -1 := by simp [poly]
  simp only [Dense.top_spec, Dense.gcd_spec, Dense.add_spec, hneg, ← sub_eq_add_neg]
  have hc : IsCoprime (poly g) (poly g - 1) := ⟨1, -1, by ring⟩
  have hl := hc.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right (poly f) _)
  have hr := hl.of_isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_right (poly f) _)
  have hne (a : F[X]) : EuclideanDomain.gcd (poly f) a ≠ 0 := by
    intro he
    have hd := EuclideanDomain.gcd_dvd_left (poly f) a
    rw [he, zero_dvd_iff] at hd
    exact hp hd
  have h := natDegree_le_of_dvd
    (hr.mul_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)) hp
  rwa [natDegree_mul (hne _) (hne _)] at h

variable [Pack F] {w : ℕ} (hw : ∀ x : F, (encode x).width ≤ w)

include hw

private theorem gcd_width (f g : List F) :
    (encode (Dense.gcd f g)).width ≤ ((Dense.top (Dense.gcd f g)).1 + 1) * (w + 1) + 1 := by
  apply (width_encode_list_le _ (fun x _ => hw x)).trans
  rw [Dense.top_spec, Dense.gcd_spec]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Dense.gcd_length f g)) _

private theorem children_bounds (m : ℕ) (v : F × F) (u : F × List F) :
    mass (children m v u) ≤ (Dense.top u.2).1 ∧
      (encode (children m v u)).width ≤ (Dense.top u.2).1 * (5 * w + 10) + 1 := by
  unfold children
  split
  · simp [mass, Tree.width]
  rename_i h
  let g := RootLists.trace u.2 v.1 m
  have hd := gcd_degrees u.2 g h
  refine ⟨by simpa [mass] using hd, ?_⟩
  have h₁ := gcd_width hw u.2 g
  have h₂ := gcd_width hw u.2 (Dense.add g [-1])
  have h₃ := Nat.mul_le_mul_right (w + 1) hd
  have h₄ := Nat.mul_le_mul_right (4 * w + 9) (Nat.one_le_iff_ne_zero.mpr h)
  have h₅ := hw u.1
  have h₆ := hw (u.1 + v.2)
  simp only [Nat.add_mul, Nat.one_mul] at h₁ h₂ h₃ h₄
  simp only [width_encode_cons, width_encode_prod, width_encode_nil]
  rw [show 5 * w + 10 = (w + 1) + (4 * w + 9) by omega, Nat.mul_add]
  unfold g at *
  omega

private theorem advance_bounds (m : ℕ) (us : List (F × List F)) (v : F × F) :
    mass (advance m us v) ≤ mass us ∧
      (encode (advance m us v)).width ≤ mass us * (5 * w + 10) + 1 := by
  induction us with
  | nil => simp [advance, mass, Tree.width]
  | cons u us ih =>
    have hc := children_bounds hw m v u
    have ha := width_encode_append (children m v u) (advance m us v)
    have hstep : advance m (u :: us) v = children m v u ++ advance m us v :=
      List.flatMap_cons
    rw [hstep]
    simp only [mass, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      Nat.add_mul] at hc ih ⊢
    omega

private theorem traversal_bound (m : ℕ) (vs : List (F × F)) (us : List (F × List F)) :
    (encode (vs.foldl (advance m) us)).width ≤
      max (encode us).width (mass us * (5 * w + 10) + 1) := by
  induction vs generalizing us with
  | nil => exact le_max_left _ _
  | cons v vs ih =>
    have hc := advance_bounds hw m us v
    rw [List.foldl_cons]
    apply (ih _).trans
    apply le_trans _ (le_max_right _ _)
    exact max_le hc.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc.1) _)

end Traversal

variable {I : Type} {X : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
  {m : I → ℕ} {f : ∀ i, List (K i)}

/-- A nonconstant residual modulus keeps each trace accumulator short. -/
theorem rootTrace (hK : PField X K) (hf : P X f) (hd : ∀ i, (Dense.top (f i)).1 ≠ 0)
    {a : ∀ i, K i} (ha : P X a) (hm : P X m) (hs : Small X m) :
    P X (fun i => RootLists.trace (f i) (a i) (m i)) := by
  refine hm.loop hs (fun i j => RootLists.trace (f i) (a i) j) ?_ P.nil ?_
  · obtain ⟨d, h⟩ := hK.bounded.list (hK.smallDenseTop hf)
    refine ⟨d, fun i j _ => ?_⟩
    have hdeg := hd i
    simp only [Dense.top_spec] at hdeg
    exact h i ⟨_, by rw [Dense.top_spec]; exact RootLists.trace_length _ _ _ hdeg⟩
  · intro J Y σ h j _ _ ht
    have k := hK.pull h
    have mon := k.denseMon (P.const Y 1) (Small.const Y 1) (ha.pull h)
    exact k.denseRem (k.denseAdd (k.denseMul ht ht) mon) (hf.pull h)

private theorem computeChildren (hK : PField X K) (hm : P X m) (hs : Small X m)
    {v : ∀ i, K i × K i} {u : ∀ i, K i × List (K i)} (hv : P X v) (hu : P X u) :
    P X (fun i => children (m i) (v i) (u i)) := by
  apply ((hK.denseTop hu.snd).fst.eq (P.const X (0 : ℕ))).branch
  · apply P.congr P.nil
    intro i
    exact (if_pos (of_decide_eq_true i.property)).symm
  · have h := Sub.restrict X (fun i => decide ((Dense.top (u i).2).1 = 0) = false)
    have k := hK.pull h
    have f' := hu.snd.pull h
    have x := hu.fst.pull h
    have g := k.rootTrace f' (fun i => of_decide_eq_false i.property) (hv.fst.pull h)
      (hm.pull h) (hs.pull h)
    have l := x.pair (k.denseGcd f' g)
    have r := (k.add x (hv.snd.pull h)).pair
      (k.denseGcd f' (k.denseAdd g (k.neg k.one).singleton))
    exact (l.cons r.singleton).congr fun i => (if_neg (of_decide_eq_false i.property)).symm

/-- Traverse the live nodes, preserving the candidate order of recursive splitting. -/
theorem rootCandidates (hK : PField X K) (hm : P X m) (hs : Small X m)
    {vs : ∀ i, List (K i × K i)} (hv : P X vs) (hf : P X f) :
    P X (fun i => (RootLists.split (m i) (vs i) (f i)).1) := by
  have h₀ := (hK.zero.pair hf).singleton
  have hlevel : P X (fun i => (vs i).foldl (advance (m i)) [(0, f i)]) := by
    refine hv.foldl h₀ ?_ ?_
    · intro J Y σ h us v hu hv'
      apply hu.flatMap
      intro L Z τ h' u _ hu'
      have h'' := h.trans h'
      exact computeChildren (hK.pull h'') (hm.pull h'') (hs.pull h'') (hv'.pull h') hu'
    · obtain ⟨w, hw⟩ := hK.bounded
      have hc := ((Small.const X 5).mul ((Small.width X).cap w)).add (Small.const X 10)
      obtain ⟨d, hd⟩ := h₀.width.max ((hK.smallDenseTop hf).mul hc).succ
      refine ⟨d, fun i j _ => ?_⟩
      apply (traversal_bound (hw i) _ _ _).trans
      simpa only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] using hd i
  refine (hlevel.flatMap (f := fun i => candidates (m i) []) ?_).congr
    fun i => traversal_spec _ _ _
  intro J Y σ h u _ hu
  have ht := ((hK.pull h).denseTop hu.snd).fst.eq (P.const Y (0 : ℕ))
  refine (ht.ite P.nil hu.fst.singleton).congr ?_
  intro j
  unfold candidates
  simp only [RootLists.split]
  split <;> simp

/-- Root extraction uses exactly the given list of coordinate pairs.
Its length supplies the trace loop count and the depth of the traversal. -/
theorem roots (hK : PField X K) {b : ∀ i, Coordinates (K i) (m i)}
    (hb : P X (fun i => (b i).pairs)) (hf : P X f) :
    P X (fun i => RootLists.roots (b i) (f i)) := by
  have hm : P X m := hb.length.congr fun i => (b i).length
  have hs : Small X m := hb.length_small.congr fun i => (b i).length
  unfold RootLists.roots
  apply (hK.rootCandidates hm hs hb hf).filter
  intro J Y σ h z _ hz
  have k := hK.pull h
  exact k.isZero (Decode.divide k hz (hf.pull h)).fst

end BinaryPT.PField
