import BinaryPT.Point
import BinaryPT.ListMap
import BinaryPT.Range
import BinaryHecke.CurveSearch

/-!
# Deterministic ordinary curve selection

Count affine solutions in the enumerated small field, then test the
order of each candidate point on the surviving curves. The first
accepted tuple determines the actual coefficients and point, including
the order chosen by the original enumeration.
-/

namespace BinaryPT

open BinaryHecke BinaryHecke.Model BinaryHecke.CurveSearch
open BinaryLog.Search (elements)

section Specification

variable {k : Type} [Field k] [DecidableEq k] [Fintype k] {d q H : ℕ}

private theorem curveCount_eq (enc : k ≃ Fin q) (A c : k) :
    ((pairs enc).filter fun p => decide (Kloosterman.eqn A c p.1 p.2)).length + 1 =
      Kloosterman.count A c := by
  have he : (elements enc).Nodup := (List.nodup_finRange q).map enc.symm.injective
  have hn : (pairs enc).Nodup := he.product he
  have h : ((pairs enc).filter fun p => decide (Kloosterman.eqn A c p.1 p.2)).toFinset =
      Finset.univ.filter (fun p : k × k => Kloosterman.eqn A c p.1 p.2) := by
    ext p
    simp [pairs_mem enc p.1 p.2]
  rw [← List.toFinset_card_of_nodup (hn.filter _), h]
  rfl

private theorem orderTest_eq {E : Type} [AddCommGroup E] [DecidableEq E] (d : ℕ) (Q : E) :
    (decide (d • Q = 0) && (List.finRange d).all fun j =>
      decide (j.val = 0) || !(decide (j.val • Q = 0))) = orderTest d Q := by
  rw [Bool.eq_iff_iff]
  simp [orderTest, or_iff_not_imp_left]

private theorem selected_tuple [CharP k 2] {enc : k ≃ Fin q} {hd : 2 < d}
    {b : Rational k d H} (hb : CurveSearch.select enc hd H = some b) :
    ∃ z w : k, (tuples enc H).find? (test d) = some ((b.A, b.c), z, w) ∧
      Model.mk b.A b.hc z w = b.Q := by
  unfold CurveSearch.select at hb
  split at hb
  · contradiction
  · rename_i t ht
    cases Option.some.inj hb
    exact ⟨t.2.1, t.2.2, ht, rfl⟩

end Specification

variable {I : Type} {X : I → Tree} {d q H : I → ℕ}

/-- Test all smaller nonzero indices by value. No factorization of the
candidate order is needed. -/
theorem P.curveOrderTest {E : I → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, DecidableEq (E i)] [∀ i, Pack (E i)] [∀ i, FaithfulPack (E i)]
    {Q : ∀ i, E i} (hd : P X d) (hs : Small X d)
    (hz : P X (fun i => (0 : E i))) (hm : PF X (fun i (n : ℕ) => n • Q i)) :
    P X (fun i => orderTest (d i) (Q i)) := by
  have h : P X (fun i => (List.finRange (d i)).all fun j =>
      decide (j.val = 0) || !(decide (j.val • Q i = 0))) := by
    apply (hd.finRange hs).all
    intro J Y σ hσ j _ hj
    exact (hj.finVal.eq (P.const Y 0)).bor ((hm hσ hj.finVal).eq (hz.pull hσ)).bnot
  exact (((hm.apply hd).eq hz).band h).congr fun _ => orderTest_eq _ _

namespace PField

variable {k : I → Type} [∀ i, Field (k i)] [∀ i, DecidableEq (k i)] [∀ i, Pack (k i)]
    [∀ i, Fintype (k i)] {enc : ∀ i, k i ≃ Fin (q i)}

/-- The enumeration of affine points is confined to the small base field. -/
theorem curveCount (hk : PField X k) (he : P X (fun i => elements (enc i)))
    {A c : ∀ i, k i} (hA : P X A) (hc : P X c) :
    P X (fun i => Kloosterman.count (A i) (c i)) := by
  have hp : P X (fun i => pairs (enc i)) := he.product he
  have hf : P X (fun i => (pairs (enc i)).filter fun p =>
      decide (Kloosterman.eqn (A i) (c i) p.1 p.2)) := by
    apply hp.filter
    intro J Y σ hσ p _ hp
    exact (hk.pull hσ).curveEqn (hA.pull hσ) (hc.pull hσ) hp.fst hp.snd
  exact hf.length.succ.congr fun i => curveCount_eq (enc i) _ _

theorem curveTuples (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hH : P X H) : P X (fun i => tuples (enc i) (H i)) := by
  have hp : P X (fun i => pairs (enc i)) := he.product he
  unfold tuples
  refine P.product (hp.filter ?_) hp
  intro J Y σ hσ a _ ha
  exact ((hk.pull hσ).curveCount (he.pull hσ) ha.fst ha.snd).eq (hH.pull hσ)

variable [∀ i, CharP (k i) 2] {hd2 : ∀ i, 2 < d i}
  {b : ∀ i, Rational (k i) (d i) (H i)}

omit [∀ i, Fintype (k i)] in
private theorem curveTest (hk : PField X k) (hd : P X d) (hs : Small X d)
    {t : ∀ i, (k i × k i) × k i × k i} (ht : P X t) :
    P X (fun i => test (d i) (t i)) := by
  apply (hk.isZero ht.fst.snd).boolCases
  · intro J Y σ _ h
    exact (P.const Y false).congr fun j => by simp [test, of_decide_eq_true (h j)]
  intro J Y σ hσ h
  let A := fun j => (t (σ j)).1.1
  let c := fun j => (t (σ j)).1.2
  have hc (j : J) : c j ≠ 0 := of_decide_eq_false (h j)
  let Q := fun j => Model.mk (A j) (hc j) (t (σ j)).2.1 (t (σ j)).2.2
  have hF := hk.pull hσ
  have hv := ht.pull hσ
  have hQ : P Y Q := hF.mkPoint (A := A) (c := c)
    hv.fst.fst hv.fst.snd hc hv.snd.fst hv.snd.snd
  have hm : PF Y (fun j (n : ℕ) => n • Q j) := by
    intro L Z τ hτ n hn
    exact (hF.pull hτ).nsmulPoint (A := fun l => A (τ l))
      (hv.fst.fst.pull hτ) hn (hQ.pull hτ)
  have := hF.faithful
  have hz := P.zeroPoint Y (fun j => k (σ j)) A c
  refine ((hd.pull hσ).curveOrderTest (Q := Q) (hs.pull hσ) hz @hm).congr ?_
  intro j
  rw [test, dif_pos (hc j)]

private theorem findCurve (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hd : P X d) (hs : Small X d) (hH : P X H) :
    P X (fun i => (tuples (enc i) (H i)).find? (test (d i))) := by
  apply (hk.curveTuples he hH).find?
  intro J Y σ hσ t _ ht
  exact (hk.pull hσ).curveTest (hd.pull hσ) (hs.pull hσ) ht

private theorem selectedFields (hk : PField X k)
    (hf : P X (fun i => (tuples (enc i) (H i)).find? (test (d i))))
    (hb : ∀ i, CurveSearch.select (enc i) (hd2 i) (H i) = some (b i)) :
    P X (fun i => (b i).A) ∧ P X (fun i => (b i).c) ∧ P X (fun i => (b i).Q) := by
  choose z w ht hQ using fun i => selected_tuple (hb i)
  have ht' : P X (fun i => (((b i).A, (b i).c), z i, w i)) := (hf.congr ht).raw.left
  refine ⟨ht'.fst.fst, ht'.fst.snd, ?_⟩
  exact (hk.mkPoint (A := fun i => (b i).A) (c := fun i => (b i).c)
    ht'.fst.fst ht'.fst.snd (fun i => (b i).hc) ht'.snd.fst ht'.snd.snd).congr hQ

/-- Encode the full option, retaining rejection when no tuple passes. -/
theorem selectCurveCode (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hd : P X d) (hs : Small X d) (hH : P X H) (hd2 : ∀ i, 2 < d i) :
    P X (fun i => (CurveSearch.select (enc i) (hd2 i) (H i)).map fun B =>
      (B.A, B.c, pointCode B.Q)) := by
  have hf := hk.findCurve he hd hs hH
  have hsome : P X (fun i => (CurveSearch.select (enc i) (hd2 i) (H i)).isSome) := by
    apply hf.isSome.congr
    intro i
    unfold CurveSearch.select
    split <;> simp_all only [Option.isSome_some, Option.isSome_none]
  apply hsome.boolCases
  · intro J Y σ hσ h
    choose B hb using fun j => Option.isSome_iff_exists.mp (h j)
    obtain ⟨hA, hc, hQ⟩ := (hk.pull hσ).selectedFields (hf.pull hσ) hb
    exact (hA.pair (hc.pair hQ.pointCode)).some.congr fun j => by rw [hb j]; rfl
  · intro J Y σ _ h
    refine (P.none Y (fun j => k (σ j) × k (σ j) × Option (k (σ j) × k (σ j)))).congr ?_
    intro j
    rw [Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (h j))]
    rfl

/-- Compute the three data fields of the rational model selected by the
ordered search. Only existence and correctness use the proof fields. -/
theorem selectCurve (hk : PField X k) (he : P X (fun i => elements (enc i)))
    (hd : P X d) (hs : Small X d) (hH : P X H)
    (hb : ∀ i, CurveSearch.select (enc i) (hd2 i) (H i) = some (b i)) :
    P X (fun i => (b i).A) ∧ P X (fun i => (b i).c) ∧ P X (fun i => (b i).Q) :=
  hk.selectedFields (hk.findCurve he hd hs hH) hb

end PField

end BinaryPT
