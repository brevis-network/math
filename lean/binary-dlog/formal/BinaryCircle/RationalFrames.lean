import BinaryCircle.ChainFrames
import BinaryHermite.OddCatalog

/-!
# Rational modifications before quotienting by the generic frame

The two enumerations at a rational place are of all neighbors of one
even or odd representative. We restrict to the even row and odd twist
orbit only afterwards. The two restricted sets are then charts on one
space of actual adjacent pairs. This proves the integral chain condition
simultaneously for every entry, including those with no directions.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite.OddHecke MulAction

variable {T U W O J : Type*} [AddCommGroup T] [AddAction T O]

/-- X and Y have a choice of frame at the generic point. The action
on both comes from the same group. The upper operation is the actual
upper modification at the place, so its reverse is lower modification
there, before a choice of odd representative. -/
structure RationalFrames (q : ℕ) (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y]
    (ι : J ↪ O) (source : U → W) (upper : T → W → Fin (q+1) → O)
    (lower : T → Twist.Seen T ι → Fin (q+1) → U) where
  even : X → U
  odd : Y → O
  repE : U → X
  repO : Twist.Seen T ι → Y
  labelE : ∀ e, even (repE e) = e
  labelO : ∀ z, odd (repO z) = z.val
  orbitE : ∀ x y, even x = even y ↔ ∃ g : G, g • y = x
  orbitO : ∀ x y, odd x = odd y ↔ ∃ g : G, g • y = x
  orderE : ∀ e, AutOrder q (Nat.card (stabilizer G (repE e)))
  orderO : ∀ z, AutOrder q (Nat.card (stabilizer G (repO z)))
  adjacent : T → X → Y → Prop
  preserve : ∀ a x y, adjacent a x y → ∀ g : G, adjacent a (g • x) (g • y)
  up : ∀ a e, Fin (q+1) ≃ {y : Y // adjacent a (repE e) y}
  down : ∀ a z, Fin (q+1) ≃ {x : X // adjacent a x (repO z)}
  up_label : ∀ a e i, odd (up a e i).val = upper a (source e) i
  down_label : ∀ a z i, even (down a z i).val = lower a z i

namespace RationalFrames

variable {q : ℕ} {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
  {ι : J ↪ O} {source : U → W} {upper : T → W → Fin (q+1) → O}
  {lower : T → Twist.Seen T ι → Fin (q+1) → U}
  (P : RationalFrames q G X Y ι source upper lower)

def evenOrder (e : U) := Nat.card (stabilizer G (P.repE e))
def oddOrder (z : Twist.Seen T ι) := Nat.card (stabilizer G (P.repO z))

theorem same_odd (g : G) (y : Y) : P.odd (g • y) = P.odd y :=
  (P.orbitO _ _).mpr ⟨g,rfl⟩

theorem repO_injective : Function.Injective P.repO := by
  intro u v h
  exact Subtype.ext ((P.labelO u).symm.trans ((congrArg P.odd h).trans (P.labelO v)))

variable (a : T) (e : U) (g : Twist.Label T ι)

/-- Restrict the geometric incidence relation to a single matrix entry. -/
def chains : SubMulAction G (X × Y) where
  carrier := {p | P.adjacent a p.1 p.2 ∧ P.even p.1 = e ∧
    (Twist.catalog T ι).tag (P.odd p.2) = some g}
  smul_mem' h p hp := by
    refine ⟨P.preserve _ _ _ hp.1 h,((P.orbitE _ _).mpr ⟨h,rfl⟩).trans hp.2.1,?_⟩
    change (Twist.catalog T ι).tag (P.odd (h • p.2)) = _
    rw [P.same_odd]
    exact hp.2.2

section Forward

variable [DecidableEq (Twist.Label T ι)]

abbrev Up := upward (Twist.catalog T ι).tag source upper a e g

def atEven (i : Up (source:=source) (upper:=upper) a e g) :
    {p : P.chains a e g // p.val.1 = P.repE e} :=
  ⟨⟨(P.repE e,(P.up a e i.val).val),
    ⟨(P.up a e i.val).property,P.labelE e,by
      rw [P.up_label]
      exact (Finset.mem_filter.mp i.property).2⟩⟩,rfl⟩

theorem atEven_bijective : Function.Bijective (P.atEven a e g) := by
  constructor
  · intro i j h
    have he := congrArg (fun p : {p : P.chains a e g // p.val.1 = P.repE e} => p.val.val.2) h
    exact Subtype.ext ((P.up a e).injective (Subtype.ext he))
  · intro p
    have hp : P.adjacent a (P.repE e) p.val.val.2 :=
      Eq.mp (congrArg (fun x => P.adjacent a x p.val.val.2) p.property) p.val.property.1
    obtain ⟨i,hi⟩ := (P.up a e).surjective ⟨_,hp⟩
    have hm : i ∈ Up (source:=source) (upper:=upper) a e g := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [← P.up_label,hi]
      exact p.val.property.2.2
    exact ⟨⟨i,hm⟩,Subtype.ext (Subtype.ext (Prod.ext p.property.symm
      (congrArg Subtype.val hi)))⟩

def forward : ChainFrames q G (P.chains a e g) X
    (fun _ : Up (source:=source) (upper:=upper) a e g => P.evenOrder e) where
  endpoint p := p.val.1
  transport _ _ := rfl
  chosen x := x = P.repE e
  exists_rep p := (P.orbitE _ _).mp ((P.labelE e).trans p.property.2.1.symm)
  unique _ _ hx hy := hy.trans hx.symm
  enumerate := Equiv.ofBijective _ (P.atEven_bijective a e g)
  weight _ := rfl
  bound _ := P.orderE e

end Forward

section Reverse

variable [Fintype T] [DecidableEq O] [DecidableEq U]

abbrev Down := downward (Twist.present T ι)
  (fun a z i => some (lower a z i)) a e g

theorem down_iff (p : Twist.Seen T ι × Fin (q+1)) :
    p ∈ Down (lower:=lower) a e g ↔
      (Twist.catalog T ι).tag p.1.val = some g ∧ lower a p.1 p.2 = e := by
  simp [Down,downward,Twist.mem_present]

def atOdd (i : Down (lower:=lower) a e g) :
    {p : P.chains a e g // ∃ z, P.repO z = p.val.2} :=
  ⟨⟨((P.down a i.val.1 i.val.2).val,P.repO i.val.1),
    ⟨(P.down a _ _).property,by
      rw [P.down_label]
      exact ((down_iff (lower:=lower) a e g _).mp i.property).2,by
      rw [P.labelO]
      exact ((down_iff (lower:=lower) a e g _).mp i.property).1⟩⟩,i.val.1,rfl⟩

theorem atOdd_bijective : Function.Bijective (P.atOdd a e g) := by
  constructor
  · rintro ⟨⟨u,i⟩,hi⟩ ⟨⟨v,j⟩,hj⟩ h
    have he := congrArg (fun p : {p : P.chains a e g // ∃ z, P.repO z = p.val.2} =>
      p.val.val) h
    have huv : u = v := P.repO_injective (congrArg Prod.snd he)
    subst v
    have hij : i = j := (P.down a u).injective (Subtype.ext (congrArg Prod.fst he))
    subst j
    rfl
  · intro p
    obtain ⟨z,hz⟩ := p.property
    have hp : P.adjacent a p.val.val.1 (P.repO z) := by
      rw [hz]
      exact p.val.property.1
    obtain ⟨i,hi⟩ := (P.down a z).surjective ⟨_,hp⟩
    have hm : (z,i) ∈ Down (lower:=lower) a e g := by
      apply (down_iff (lower:=lower) a e g _).mpr
      constructor
      · change (Twist.catalog T ι).tag z.val = _
        rw [← P.labelO,hz]
        exact p.val.property.2.2
      · change lower a z i = e
        rw [← P.down_label,hi]
        exact p.val.property.2.1
    exact ⟨⟨(z,i),hm⟩,Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hi) hz))⟩

def backward : ChainFrames q G (P.chains a e g) Y
    (fun i : Down (lower:=lower) a e g => P.oddOrder i.val.1) where
  endpoint p := p.val.2
  transport _ _ := rfl
  chosen y := ∃ z, P.repO z = y
  exists_rep p := by
    let z : Twist.Seen T ι := ⟨P.odd p.val.2,g,p.property.2.2⟩
    obtain ⟨h,hh⟩ := (P.orbitO _ _).mp (P.labelO z)
    exact ⟨h,z,hh.symm⟩
  unique h y hy hy' := by
    obtain ⟨u,rfl⟩ := hy
    obtain ⟨v,hv⟩ := hy'
    have he : v = u := Subtype.ext (by
      rw [← P.labelO,← P.labelO,hv,P.same_odd])
    exact hv.symm.trans (congrArg P.repO he)
  enumerate := Equiv.ofBijective _ (P.atOdd_bijective a e g)
  weight _ := rfl
  bound i := P.orderO i.val.1

variable [DecidableEq (Twist.Label T ι)]

/-- Both sides count the same pairs. No orbit cardinalities or
stabilizer orders for the pairs are required as inputs. -/
def atlas : ChainAtlas q
    (fun _ : Up (source:=source) (upper:=upper) a e g => P.evenOrder e)
    (fun i : Down (lower:=lower) a e g => P.oddOrder i.val.1) :=
  (P.forward a e g).atlas (P.backward a e g)

end Reverse
end RationalFrames
end BinaryCircle
