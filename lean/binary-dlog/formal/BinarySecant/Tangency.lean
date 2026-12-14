import BinarySecant.TangentBasic
import BinarySecant.NormPencil

/-!
# Tangency, ordinary incidence and boundary incidence

The translated grid is tangent at exactly the pairs of labels
(k t, k (t-A)) of the trace fiber. The plane meets the rational
quadric in the single point f(t-r) there. Away from these entries
the raw incidence is either zero or one. A boundary point is incident
exactly along its row and column, including their intersection.
-/

noncomputable section

namespace BinarySecant.Tangent

open BinaryCircle Plane

variable {T Γ K I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field K] [CommRing R]
  {D : Data T Γ (Option K) I R} {q : ℕ} [DecidableEq Γ] [DecidableEq K]
  {U : Covers Γ K} (S : Section D q U) (P : Pencil D) (r : Active T) (a : I × I)

omit [DecidableEq Γ] [DecidableEq K] [Field K] in
theorem marks_iff (t : Trace D) :
    let p := pair P r.val a.1
    let p' := pair P (-r.val) a.2
    Marks D.A (D.ι r.val) p.1 p.2 p'.1 p'.2 t.val ↔
      (P.k t,P.k (P.shift t)) = a := by
  have h₁ := P.conjugate r.val a.1 t
  have h₂ := P.conjugate (-r.val) a.2 (P.shift t)
  dsimp only at h₁ h₂
  rw [Prod.ext_iff,h₁,h₂,P.shift_val,map_neg]
  simp only [Marks,pair,sub_eq_iff_eq_add,← sub_eq_add_neg,eq_sub_iff_add_eq]

omit [DecidableEq Γ] [DecidableEq K] [Field K] in
theorem separate (v : T) (t : Trace D) : P.k t ≠ P.v v := by
  rw [ne_eq,P.k_mem]
  have hne (u : T) : t.val ≠ D.ι u := by
    intro h
    apply P.odd u
    rw [← Pencil.tr_base D,← h,t.property]
  rcases P.v_pair v with h|h <;> simp only [h,hne,false_or,not_false_eq_true]

variable [DecidableEq I] [Fintype (Trace D)]

omit [DecidableEq Γ] [DecidableEq K] [Field K] in
theorem regular (v : T)
    (h : a.1 = P.v (v+r.val) ∨ a.2 = P.v (v-r.val)) : a ∉ Norm.special P := by
  intro ha
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
  exact h.elim (separate P _ t) (separate P _ (P.shift t))

namespace Section
include S

omit [Fintype (Trace D)] [DecidableEq I] in
theorem boundary_eval (v : T) :
    (form P U r a).eval (D.z true v) (frob q (D.z true v)) = 0 ↔
      a.1 = P.v (v+r.val) ∨ a.2 = P.v (v-r.val) := by
  have h := S.on_curve P r a (D.ι v)
  dsimp only at h
  rw [Pencil.fixed] at h
  rw [Data.z,h,eq_comm (a:=a.1),eq_comm (a:=a.2),sub_eq_add_neg v r.val]
  exact or_congr (P.rat _ _ _).symm (P.rat _ _ _).symm

variable [CharP K 2]

/-- The special subset is independent of the shift r. -/
theorem special_iff : (form P U r a).disc = 0 ↔ a ∈ Norm.special P := by
  have h₁ := pair_sum P r.val a.1
  have h₂ := pair_neg_sum P r.val a.2
  rw [tangent_iff (Pencil.fixed D (D.b true)) P.anti P.distinct (Pencil.fixed D r.val)
    h₁ h₂ (P.types _ _) (P.types _ _) S.left S.right (form_ne P U r a)
    (S.vanishes P r a),Norm.special,Finset.mem_image]
  constructor
  · rintro ⟨t,ht,hm⟩
    let w : Trace D := ⟨t,D.inj ((D.tr_spec _).trans ht)⟩
    exact ⟨w,Finset.mem_univ _,(marks_iff P r a w).mp hm⟩
  rintro ⟨t,_,he⟩
  exact ⟨t.val,by rw [← D.tr_spec,t.property],(marks_iff P r a t).mpr he⟩

theorem boundary_mult (v : T) :
    Rows.mult P r a (D.z true v) =
      if a.1=P.v (v+r.val) ∨ a.2=P.v (v-r.val) then 1 else 0 := by
  simp only [S.multiplicity P r a,Raw.mult,S.boundary_eval P r a,S.special_iff P r a]
  split
  · exact if_neg (regular P r a v (by assumption))
  rfl

omit [Fintype (Trace D)] [DecidableEq I] [CharP K 2] in
theorem tangent_eval (t : Trace D) (x y : Option K) :
    (form P U r (P.k t,P.k (P.shift t))).eval x y = 0 ↔
      x = D.label true (t.val-D.ι r.val) ∨ y = frob q (D.label true (t.val-D.ι r.val)) := by
  let s := (P.k t,P.k (P.shift t))
  have hm := (marks_iff P r s t).mpr rfl
  have he := hm.eval (pair_sum _ _ _) (pair_neg_sum _ _ _) S.left S.right
    (form_ne P U r s) (S.vanishes P r s) x y
  have hs : D.σ (D.ι (D.b true) - t.val - D.ι r.val) = t.val - D.ι r.val := by
    have htr := D.tr_spec t.val
    rw [t.property] at htr
    rw [map_sub,Pencil.fixed,htr,add_sub_cancel_left,D.invol]
  rw [S.first,S.second,hs] at he
  exact he

omit [Fintype (Trace D)] [DecidableEq I] [CharP K 2] in
theorem tangent_point [Fintype K] (hK : Fintype.card K = q^2)
    (t : Trace D) (x : Option K) :
    (form P U r (P.k t,P.k (P.shift t))).eval x (frob q x) = 0 ↔
      x = D.label true (t.val-D.ι r.val) := by
  have h : Function.Involutive (frob q : Option K → Option K) := by
    intro a
    cases a <;> simp [frob,pow_twice hK]
  rw [S.tangent_eval,h.injective.eq_iff,or_self]

theorem tangent_mult [Fintype K] (hK : Fintype.card K = q^2) (t : Trace D) (x : Option K) :
    Rows.mult P r (P.k t,P.k (P.shift t)) x =
      if x = D.label true (t.val-D.ι r.val) then q+1 else 0 := by
  have ha : (P.k t,P.k (P.shift t)) ∈ Norm.special P :=
    Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  simp only [S.multiplicity P r,Raw.mult,S.tangent_point P r hK,S.special_iff P r,if_pos ha]

theorem regular_mult (ha : a ∉ Norm.special P) (x : Option K) :
    Rows.mult P r a x = if (form P U r a).eval x (frob q x) = 0 then 1 else 0 := by
  rw [S.multiplicity,Raw.mult,if_neg ((S.special_iff P r a).not.mpr ha)]

variable {Z : Type*} [CommRing Z]

theorem geometryRows (h : Zˣ) (hh : h.val = (q:Z)+1)
    (M : Matrix (I × I) (Option K) Z)
    (boundary : ∀ a t, M a (D.z true t) = edge h (P.v (t+r.val)) (P.v (t-r.val)) a)
    (interior : ∀ a x, x ∉ Set.range (D.z true) →
      M a x = if (form P U r a).eval x (frob q x) = 0 then 1 else 0) :
    Rows.GeometryRows P r (Norm.special P) h M where
  boundary := boundary
  regular a t := regular P r a t
  boundary_mult a t := S.boundary_mult P r a t
  interior a x hx := by
    rw [interior a x hx,S.multiplicity P r a x,Raw.mult,weight]
    by_cases ha : a ∈ Norm.special P <;>
      simp [S.special_iff P r a,ha,hh]

end Section
end BinarySecant.Tangent

end
