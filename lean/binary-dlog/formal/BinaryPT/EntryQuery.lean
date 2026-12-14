import BinaryPT.EntryData
import BinaryPT.Residues

/-!
# Individual coefficients of the projected system

A singleton row is evaluated by comparing the two encoded columns.
The two entries of a divisor are always added, including when they
coincide. Only the chosen projective copy is accessed.
-/

namespace BinaryPT.PPlan

open BinaryCircle BinaryHecke BinarySecant
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree}

private theorem single {m : I → ℕ} {C : I → Type}
    [∀ i, Pack (C i)] [∀ i, FaithfulPack (C i)] [∀ i, DecidableEq (C i)]
    {c k : ∀ i, C i} {v : ∀ i, ZMod (m i)}
    (hm : P X m) (hc : P X c) (hk : P X k) (hv : P X v) :
    P X (fun i => (Pi.single (k i) (v i) : C i → ZMod (m i)) (c i)) :=
  ((hc.eq hk).ite hv hm.zzero).congr fun i => by simp [Pi.single_apply]

variable {T U : I → Type} [∀ i, Pack (T i)] [∀ i, Pack (U i)]

private theorem originalCol {c : ∀ i, U i ⊕ T i} (hc : P X c) :
    P X (fun i => Projected.originalCol (c i)) := by
  apply hc.sumCases
  · intro J Y σ _ x he hx
    refine (((P.const Y true).pair hx).inl (B := fun j => T (σ j))).congr ?_
    intro j
    rw [he j]
    rfl
  · intro J Y σ _ x he hx
    refine (hx.inr (A := fun j => Bool × U (σ j))).congr ?_
    intro j
    rw [he j]
    rfl

variable {K E Γ F : I → Type} {n q d : I → ℕ}
  [∀ i, Field (K i)] [∀ i, AddCommGroup (E i)]
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (E i)] [∀ i, Pack (Γ i)] [∀ i, Pack (F i)]
  {D : ∀ i, Elliptic.Data (q i) (d i) (E i) (K i)}
  {B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (U i) (F i)}

private theorem sub (h : PPlan X B) {x y : ∀ i, T i} (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) :=
  (h.add (.self X) hx (h.neg (.self X) hy)).congr fun _ => (sub_eq_add_neg _ _).symm

variable {c : ∀ i, Cols (T i) (U i)} {t : ∀ i, Γ i}
  {a : ∀ i, T i} {u v : ∀ i, F i}

private theorem pointRow (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ha : P X a) (hu : P X u) (hv : P X v) :
    P X (fun i => Matrix.pointRow true
      (fun x => ((B i).data.mult true (a i) (u i) (v i) x : ZMod (remaining (n i) (q i))))
      (c i)) := by
  apply hc.sumCases
  · intro J Y σ hs x he hx
    have hp := h.mult hs ((ha.pull hs).pair ((hu.pull hs).pair ((hv.pull hs).pair hx.snd)))
    have hl := hm.pull hs
    refine (((P.const Y true).eq hx.fst).ite (hl.znatCast hp) hl.zzero).congr ?_
    intro j
    rw [he j]
    rfl
  · intro J Y σ hs x he _
    refine (hm.zzero.pull hs).congr ?_
    intro j
    rw [he j]
    rfl

variable [∀ i, FaithfulPack (T i)] [∀ i, FaithfulPack (U i)]
  [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (U i)]

private theorem thetaRow (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ht : P X t) :
    P X (fun i => (B i).data.thetaRow true (t i) (c i)) :=
  single hm hc (h.sub h.b (h.tr (.self X) ht)).inr (h.character (.self X) ht)

variable [∀ i, NeZero (remaining (n i) (q i))]

private theorem totalRow (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ha : P X a) (hu : P X u) :
    P X (fun i => (B i).data.totalRow true (a i) (u i) (c i)) := by
  have hd := h.divisor (.self X) ha hu
  exact hm.zadd (h.thetaRow hm hc hd.fst) (h.thetaRow hm hc hd.snd)

private theorem symmetry (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ha : P X a) :
    P X (fun i => (B i).data.matrix (.inl (a i)) (c i)) :=
  hm.zsub (single hm hc (h.neg (.self X) ha).inr hm.zone) (single hm hc ha.inr hm.zone)

private theorem fiber (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ht : P X t) :
    P X (fun i => (B i).data.matrix (.inr (.inl (true, t i))) (c i)) :=
  hm.zsub (single hm hc ((P.const X true).pair (h.label (.self X) ht)).inl hm.zone)
    (hm.zadd (h.thetaRow hm hc ht) (h.thetaRow hm hc (h.partner (.self X) ht)))

private theorem circle (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    (hc : P X c) (ha : P X a) (hu : P X u) (hv : P X v) :
    P X (fun i => (B i).data.matrix (.inr (.inr (true, a i, u i, v i))) (c i)) :=
  hm.zsub (h.pointRow hm hc ha hu hv)
    (hm.zadd (h.totalRow hm hc (h.sub h.b ha) hu)
      (h.totalRow hm hc (h.add (.self X) h.b ha) hv))

private theorem baseEntry (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i)))
    {r : ∀ i, Projected.BaseRows (T i) (Γ i) (F i)}
    (hr : P X r) (hc : P X c) :
    P X (fun i => (B i).data.matrix (Projected.originalRow (r i)) (c i)) := by
  apply hr.sumCases
  · intro J Y σ hs a he ha
    refine ((h.pull hs).symmetry (hm.pull hs) (hc.pull hs) ha).congr ?_
    intro j
    rw [he j]
    rfl
  · intro J Y σ hs z he hz
    apply hz.sumCases
    · intro N Z τ ht t ht' hp
      have hu := hs.trans ht
      refine ((h.pull hu).fiber (hm.pull hu) (hc.pull hu) hp).congr ?_
      intro k
      rw [he (τ k), ht' k]
      rfl
    · intro N Z τ ht p hp' hp
      have hu := hs.trans ht
      refine ((h.pull hu).circle (hm.pull hu) (hc.pull hu) hp.fst hp.snd.fst hp.snd.snd).congr ?_
      intro k
      rw [he (τ k), hp' k]
      rfl

/-- Uniform coefficient lookup for every row and column. In a base row
the copied columns are zero. The copy rows have one positive entry and
one negative entry, with the latter indexed by doubling. -/
theorem matrix (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i))) :
    PF₂ X (fun i r k => Projected.matrix (B i).data BinarySecant.index r k) := by
  intro J Y σ hs r k hr hk
  apply hr.sumCases
  · intro N Z τ ht a he ha
    apply (hk.pull ht).sumCases
    · intro V W ρ hv c hc' hc
      have hw := hs.trans (ht.trans hv)
      refine ((h.pull hw).baseEntry (hm.pull hw) (ha.pull hv) (originalCol hc)).congr ?_
      intro v
      rw [he (ρ v), hc' v]
      rfl
    · intro V W ρ hv j hj' _
      refine (hm.zzero.pull (hs.trans (ht.trans hv))).congr ?_
      intro v
      rw [he (ρ v), hj' v]
      rfl
  · intro N Z τ ht j hj' hj
    have hw := hs.trans ht
    have hl := hm.pull hw
    have hc := hk.pull ht
    have hp := single hl hc hj.inr hl.zone
    have hn := single hl hc (h.index hw hj).inr.inl hl.zone
    refine (hl.zsub hp hn).congr ?_
    intro k
    rw [hj' k]
    rfl

end BinaryPT.PPlan
