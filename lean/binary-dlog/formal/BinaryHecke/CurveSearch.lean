import BinaryHecke.LangSearch

/-!
# Deterministic selection of the ordinary model

The coefficient search and the rational point search use the same
ordered list of pairs over k. The group order test is computed once per
coefficient pair. For each surviving curve, at most q² pairs have to
be checked for the point order. Only the Lang search uses K.
-/

namespace BinaryHecke.CurveSearch

open BinaryLog.Search Model BinaryRoots

variable {q d m H : ℕ} {k K : Type*}

section Order

variable {E : Type*} [AddCommGroup E] [DecidableEq E]

/-- Test exact order without factoring d. -/
def orderTest (d : ℕ) (Q : E) : Bool :=
  decide (d • Q = 0 ∧ ∀ i : Fin d, i.val ≠ 0 → i.val • Q ≠ 0)

theorem orderTest_iff (hd : 0 < d) (Q : E) :
    orderTest d Q = true ↔ addOrderOf Q = d := by
  rw [orderTest,decide_eq_true_eq]
  constructor
  · rintro ⟨h₀,h₁⟩
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h₀
    rcases (Nat.le_of_dvd hd hdiv).eq_or_lt with h|h
    · exact h
    exact (h₁ ⟨_,h⟩ (Nat.pos_of_dvd_of_pos hdiv hd).ne' (addOrderOf_nsmul_eq_zero Q)).elim
  · intro ho
    refine ⟨addOrderOf_dvd_iff_nsmul_eq_zero.mp ho.dvd,?_⟩
    intro i hi hh
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (addOrderOf_dvd_of_nsmul_eq_zero hh)
    rw [ho] at hle
    exact i.isLt.not_ge hle

end Order

def pairs (enc : k ≃ Fin q) : List (k × k) := (elements enc) ×ˢ (elements enc)

theorem pairs_length (enc : k ≃ Fin q) : (pairs enc).length = q^2 := by
  rw [pairs,List.length_product,length_elements,sq]

theorem pairs_mem (enc : k ≃ Fin q) (x y : k) : (x,y) ∈ pairs enc := by
  have h (z : k) : z ∈ elements enc :=
    List.mem_map.mpr ⟨enc z,List.mem_finRange _,enc.symm_apply_apply z⟩
  exact List.mem_product.mpr ⟨h x,h y⟩

variable [Field k] [DecidableEq k] [Fintype k] [CharP k 2]

/-- The requested point count is tested before enumerating affine pairs. -/
def tuples (enc : k ≃ Fin q) (H : ℕ) : List ((k × k) × k × k) :=
  ((pairs enc).filter fun a => decide (Kloosterman.count a.1 a.2 = H)) ×ˢ (pairs enc)

omit [CharP k 2] in
theorem tuples_length (enc : k ≃ Fin q) (H : ℕ) : (tuples enc H).length ≤ q^4 := by
  rw [tuples,List.length_product]
  apply (Nat.mul_le_mul_right _ (List.length_filter_le _ _)).trans
  rw [pairs_length]
  exact le_of_eq (by ring)

def test (d : ℕ) (t : (k × k) × k × k) : Bool :=
  if hc : t.1.2 ≠ 0 then orderTest d (Model.mk t.1.1 hc t.2.1 t.2.2) else false

/-- The data supplied by the search in the small field. -/
structure Rational (k : Type*) [Field k] [DecidableEq k] [Fintype k] (d H : ℕ) where
  A : k
  c : k
  hc : c ≠ 0
  card : Kloosterman.count A c = H
  Q : Point k A c
  order : addOrderOf Q = d

private def certify (enc : k ≃ Fin q) (hd : 2 < d) (H : ℕ)
    (t : (k × k) × k × k) (ht : (tuples enc H).find? (test d) = some t) :
    Rational k d H := by
  have hm := List.mem_of_find?_eq_some ht
  have htest := List.find?_some ht
  have hc : t.1.2 ≠ 0 := by intro h; simp [test,h] at htest
  have hcard : Kloosterman.count t.1.1 t.1.2 = H :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_product.mp hm).1).2
  refine ⟨t.1.1,t.1.2,hc,hcard,Model.mk _ hc t.2.1 t.2.2,?_⟩
  rw [test,dif_pos hc,orderTest_iff (by omega)] at htest
  exact htest

/-- The first accepted tuple, with its mathematical certificates. -/
def select (enc : k ≃ Fin q) (hd : 2 < d) (H : ℕ) : Option (Rational k d H) :=
  match he : (tuples enc H).find? (test d) with
  | none => none
  | some t => some (certify enc hd H t he)

/-- A required model and point are only needed to prove nonfailure. -/
theorem select_spec (enc : k ≃ Fin q) (hd : 2 < d)
    (hex : ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = H ∧
      ∃ Z : Point k A c, addOrderOf Z = d) :
    ∃ b, select enc hd H = some b := by
  obtain ⟨A,c,hc,hcard,Z,hZ⟩ := hex
  have hne : Z ≠ 0 := by intro h; rw [h,addOrderOf_zero] at hZ; omega
  let t := ((A,c),x Z,y Z)
  have hm : t ∈ tuples enc H :=
    List.mem_product.mpr ⟨List.mem_filter.mpr ⟨pairs_mem enc A c,decide_eq_true hcard⟩,
      pairs_mem enc _ _⟩
  have ht : test d t = true := by
    unfold t
    simp only [test,dif_pos hc]
    rw [LangSearch.mk_point hc Z hne,orderTest_iff (by omega)]
    exact hZ
  unfold select
  split
  · rename_i h
    exact ((List.find?_eq_none.mp h) t hm ht).elim
  · exact ⟨_,rfl⟩

variable [Field K] [CharP K 2] [DecidableEq K] [Fintype K] [Algebra k K]

/-- Data in the ambient field. No solution of a discrete logarithm
problem is part of this structure. -/
structure Prepared (k K : Type*) [Field k] [Field K] [Algebra k K] [CharP k 2]
    [Fintype k] [DecidableEq k] [DecidableEq K] (q d H : ℕ) where
  A : k
  c : k
  hc : c ≠ 0
  card : Kloosterman.count A c = H
  D : Elliptic.Data q d (Point K A c) K
  model : Anti.Ordinary D (algebraMap k K A) (algebraMap k K c)
  hA : (algebraMap k K A)^q = algebraMap k K A
  hC : (algebraMap k K c)^q = algebraMap k K c
  hmk : Finish.Represents D (algebraMap k K A) (algebraMap k K c) (Model.mk A hc)
  frob : D.π = π K A c
  coord : D.x = x

private noncomputable def assemble (hk : Fintype.card k = q) (hd : 2 < d)
    (b : Rational k d H) (P : Point K b.A b.c)
    (hP : π K b.A b.c P = P + includePoint K b.A b.c b.Q) :
    Prepared k K q d H := by
  have ho : addOrderOf (includePoint K b.A b.c b.Q) = d := (include_order b.Q).trans b.order
  have hfix := include_fixed (K:=K) b.Q
  refine ⟨b.A,b.c,b.hc,b.card,data hk hd _ P ho hfix hP,
    ordinary hk hd _ P ho hfix hP b.hc,?_,?_,represents b.hc rfl,rfl,rfl⟩
  · rw [← map_pow,← hk,FiniteField.pow_card]
  · rw [← map_pow,← hk,FiniteField.pow_card]

/-- Select the curve and solve its Lang equation. -/
noncomputable def prepare (enc : k ≃ Fin q) (basis : Coordinates K m) (hd : 2 < d)
    (H : ℕ) : Option (Prepared k K q d H) :=
  (select enc hd H).bind fun b =>
    let Z := includePoint K b.A b.c b.Q
    match h : LangSearch.solve basis q b.hc Z with
    | none => none
    | some P => some (assemble ((Fintype.card_congr enc).trans (Fintype.card_fin _))
        hd b P (LangSearch.sound basis q b.hc Z P h))

/-- Correctness of the deterministic searches, independently of the
argument supplying existence of the initial rational point. -/
theorem prepare_spec (enc : k ≃ Fin q) (basis : Coordinates K m) (hd : 2 < d)
    (hK : Fintype.card K = q^d) (hcard : Fintype.card K = 2^m)
    (hex : ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = H ∧
      ∃ Z : Point k A c, addOrderOf Z = d) :
    ∃ b, prepare enc basis hd H = some b := by
  have hk := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  obtain ⟨b,hb⟩ := select_spec enc hd hex
  have ho : addOrderOf (includePoint K b.A b.c b.Q) = d := (include_order b.Q).trans b.order
  obtain ⟨P,hP,_⟩ := LangSearch.solve_spec basis hcard hk hK b.hc hd _ ho (include_fixed b.Q)
  rw [prepare,hb,Option.bind_some]
  dsimp only
  split
  · rename_i h
    rw [hP] at h
    contradiction
  · exact ⟨_,rfl⟩

end BinaryHecke.CurveSearch
