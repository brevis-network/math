import BinaryCircle.NuConcrete
import BinaryHecke.CurveSearch

/-!
# Ordered lists for the finite labels of the circle plan

Here J is the quadratic field, with its chosen enumeration. The
quadratic list is obtained by testing all q^4 affine pairs and including
the origin. The scalar list uses only the two coordinate power tests.
The geometric homomorphisms are used solely in proofs of these tests.
-/

namespace BinaryCircle.NuLabels

open BinaryHecke BinaryHecke.Model BinaryCircle.Nu BinaryLog.Search

variable {k J : Type*} [Field k] [Field J] [Algebra k J] [CharP k 2] [DecidableEq J]
  {q : ℕ} {A C : k} (enc : J ≃ Fin (q^2))

/-- Every affine pair is tried. Failed tests go to the origin and their
duplicates are removed. -/
def quadratic (A : k) (hc : C ≠ 0) : List (Point J A C) :=
  (0 :: (CurveSearch.pairs enc).map (fun z => Model.mk A hc z.1 z.2)).dedup

theorem quadratic_mem (hc : C ≠ 0) (P : Point J A C) : P ∈ quadratic enc A hc := by
  rw [quadratic,List.mem_dedup,List.mem_cons]
  by_cases h : P=0
  · exact Or.inl h
  exact Or.inr (List.mem_map.mpr ⟨(x P,y P),CurveSearch.pairs_mem enc _ _,LangSearch.mk_point hc P h⟩)

theorem quadratic_length (A : k) (hc : C ≠ 0) :
    (quadratic enc A hc).length ≤ q^4+1 := by
  unfold quadratic
  apply le_trans (List.dedup_sublist _).length_le
  rw [List.length_cons,List.length_map,CurveSearch.pairs_length,← pow_mul]

@[instance_reducible] def quadraticType (A : k) (hc : C ≠ 0) : Fintype (Point J A C) :=
  Fintype.ofList (quadratic enc A hc) (quadratic_mem enc hc)

theorem quadratic_card (A : k) (hc : C ≠ 0) :
    (quadratic enc A hc).length = Nat.card (Point J A C) := by
  let : Fintype (Point J A C) := quadraticType enc A hc
  rw [← List.toFinset_card_of_nodup (l:=quadratic enc A hc) (List.nodup_dedup _),
    Nat.card_eq_fintype_card]
  rfl

def antiTest (q : ℕ) (P : Point J A C) : Bool :=
  decide (x P ^ q = x P ∧ y P ^ q = y P + x P)

variable [CharP J 2] [Fintype k]

omit [CharP k 2] in
theorem antiTest_iff (hk : Fintype.card k=q) (P : Point J A C) :
    antiTest q P=true ↔ P ∈ T (π J A C) := by
  rw [antiTest,decide_eq_true_eq,mem_T,← hk,← x_frob,← y_frob,← y_neg]
  constructor
  · rintro ⟨hx,hy⟩
    by_cases h : P=0
    · simp [h]
    have hinj : Function.Injective (π J A C) :=
      WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
        (FiniteField.frobeniusAlgHom k J)
    apply AffineQuotient.point_eq ((map_ne_zero_iff _ hinj).mpr h) (neg_ne_zero.mpr h)
    · rw [x_neg,hx]
    · exact hy
  · intro he
    rw [he,x_neg]
    exact ⟨rfl,rfl⟩

def toTwist (hk : Fintype.card k=q) (P : Point J A C) : Option (T (π J A C)) :=
  if h : antiTest q P=true then some ⟨P,(antiTest_iff hk P).mp h⟩ else none

def scalar (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) : List (T (π J A C)) :=
  ((quadratic enc A hc).filterMap (toTwist hk)).dedup

theorem scalar_mem (hc : C ≠ 0) (hk : Fintype.card k=q) (V : T (π J A C)) :
    V ∈ scalar enc A hc hk := by
  rw [scalar,List.mem_dedup]
  apply List.mem_filterMap.mpr
  exact ⟨V.val,quadratic_mem enc hc _,by rw [toTwist,dif_pos ((antiTest_iff hk V.val).mpr V.property)]⟩

theorem scalar_length (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) :
    (scalar enc A hc hk).length ≤ (quadratic enc A hc).length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

@[instance_reducible] def scalarType (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) : Fintype (T (π J A C)) :=
  Fintype.ofList (scalar enc A hc hk) (scalar_mem enc hc hk)

theorem scalar_card (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) :
    (scalar enc A hc hk).length = Nat.card (T (π J A C)) := by
  let : Fintype (T (π J A C)) := scalarType enc A hc hk
  rw [← List.toFinset_card_of_nodup (l:=scalar enc A hc hk) (List.nodup_dedup _),
    Nat.card_eq_fintype_card]
  rfl

theorem scalar_bound (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) :
    (scalar enc A hc hk).length ≤ 2*q := by
  rw [scalar_card,← hk]
  exact T_bound A C

def projective : List (Option J) := none :: (elements enc).map some

omit [Field J] [DecidableEq J] [CharP J 2] in
theorem projective_mem (x : Option J) : x ∈ projective enc := by
  cases x with
  | none => exact List.mem_cons_self
  | some x =>
    have hx : x ∈ elements enc := List.mem_map.mpr ⟨enc x,List.mem_finRange _,enc.symm_apply_apply x⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

omit [Field J] [DecidableEq J] [CharP J 2] in
theorem projective_length : (projective enc).length=q^2+1 := by simp [projective]

variable [Fintype J] (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)

def power (A : k) (hc : C ≠ 0) (q : ℕ) (P : Point J A C) : Point J A C :=
  if P=0 then 0 else Model.mk A hc (x P ^ q) (y P ^ q)

include hk in
omit [CharP J 2] [Fintype J] in
theorem power_eq (hc : C ≠ 0) (P : Point J A C) :
    power A hc q P = π J A C P := by
  by_cases h : P=0
  · simp [power,h]
  have hinj : Function.Injective (π J A C) :=
    WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
      (FiniteField.frobeniusAlgHom k J)
  rw [power,if_neg h,← hk,← x_frob,← y_frob,LangSearch.mk_point hc _ ((map_ne_zero_iff _ hinj).mpr h)]

include hk hJ in
omit [CharP k 2] [CharP J 2] in
theorem frob_square (P : Point J A C) : π J A C (π J A C P)=P := by
  by_cases h : P=0
  · simp [h]
  have hinj : Function.Injective (π J A C) :=
    WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
      (FiniteField.frobeniusAlgHom k J)
  have hn := (map_ne_zero_iff _ hinj).mpr h
  apply AffineQuotient.point_eq ((map_ne_zero_iff _ hinj).mpr hn) h
  · rw [x_frob,x_frob,← pow_mul,hk,← pow_two,← hJ,FiniteField.pow_card]
  · rw [y_frob,y_frob,← pow_mul,hk,← pow_two,← hJ,FiniteField.pow_card]

def geometry (A : k) (hc : C ≠ 0) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2) :
    BinaryCircle.Geometry (T (π J A C)) (Point J A C) where
  ι := { toFun := fun t => t.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  σ := { toFun := fun Z => -power A hc q Z
         map_zero' := by rw [power_eq hk,map_zero,neg_zero]
         map_add' := fun _ _ => by simp only [power_eq hk,map_add,neg_add] }
  tr := { toFun := fun Z => ⟨Z-power A hc q Z,(mem_T _ _).mpr (by
            rw [power_eq hk,map_sub,frob_square hk hJ,neg_sub])⟩
          map_zero' := Subtype.ext (by change (0:Point J A C) - power A hc q 0 = 0; rw [power_eq hk,map_zero,sub_self])
          map_add' := fun _ _ => Subtype.ext (by
            simp only [power_eq hk,map_add,AddSubgroup.coe_add]; abel) }
  inj := Subtype.val_injective
  invol Z := by
    change -power A hc q (-power A hc q Z)=Z
    rw [power_eq hk,power_eq hk,map_neg,frob_square hk hJ,neg_neg]
  fixed Z := by
    change -power A hc q Z=Z ↔ ∃ t : T (π J A C), t.val=Z
    rw [power_eq hk,neg_eq_iff_eq_neg,← mem_T]
    exact ⟨fun h => ⟨⟨Z,h⟩,rfl⟩,by rintro ⟨t,rfl⟩; exact t.property⟩
  tr_spec Z := sub_eq_add_neg _ _

end BinaryCircle.NuLabels
