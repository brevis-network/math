import BinarySecant.PencilBasic
import BinarySecant.RowPairs

/-!
# Incidence in a translated pencil

The two parameter maps have fibers of size two, indexed by the
involution of the rational pair or by conjugation. Translation gives
an unambiguous row of the finite circle matrix for every pair of
indices. All reindexing proofs use unordered pairs.
-/

namespace BinarySecant.Pencil

open BinaryCircle

variable {T Γ X J R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X J R} (P : Pencil D)

include P in
private theorem belongs {x y : Γ} {a : T} {i j : J}
    (hi : D.pair a i = (x,y) ∨ D.pair a i = (y,x)) :
    i = j ↔ x = (D.pair a j).1 ∨ x = (D.pair a j).2 := by
  constructor
  · rintro rfl
    rcases hi with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · intro hx
    have hu := P.complete _ _ _ (P.sum a j) (P.types a j)
    refine hu.unique ?_ (Or.inl Prod.mk.eta.symm)
    have hxy : x+y = D.ι a := by
      rcases hi with h|h
      · simpa only [h] using P.sum a i
      · rw [add_comm]
        simpa only [h] using P.sum a i
    rcases hx with h|h
    · have hy := add_left_cancel ((congrArg (· + y) h.symm).trans
        (hxy.trans (P.sum a j).symm))
      rw [h,hy] at hi
      exact hi
    · have hy := add_left_cancel ((congrArg (· + y) h.symm).trans
        (hxy.trans ((P.sum a j).symm.trans (add_comm _ _))))
      rw [h,hy] at hi
      exact hi.symm

theorem v_mem (a : T) (i : J) :
    P.v a = i ↔ D.ι a = (D.pair (D.b true) i).1 ∨ D.ι a = (D.pair (D.b true) i).2 :=
  P.belongs (P.v_pair a)

theorem k_mem (a : Trace D) (i : J) :
    P.k a = i ↔ a.val = (D.pair (D.b true) i).1 ∨ a.val = (D.pair (D.b true) i).2 :=
  P.belongs (P.k_pair a)

theorem v_iff (a b : T) : P.v b = P.v a ↔ b = a ∨ b = D.b true - a := by
  rw [P.v_mem]
  rcases P.v_pair a with h|h
  · simp only [h,D.inj.eq_iff]
  · simp only [h,D.inj.eq_iff,or_comm]

theorem v_add (a b : T) : P.v a = P.v b ↔ a = b ∨ a + b = D.b true := by
  rw [P.v_iff,eq_sub_iff_add_eq]

theorem k_iff (a b : Trace D) : P.k b = P.k a ↔ b = a ∨ b = P.conj a := by
  rw [P.k_mem]
  rcases P.k_pair a with h|h
  · simp only [h,Subtype.ext_iff,P.conj_val]
  · simp only [h,Subtype.ext_iff,P.conj_val,or_comm]

theorem special_injective : Function.Injective (fun a => (P.k a,P.k (P.shift a))) := by
  intro a b he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  rcases (P.k_iff b a).mp h₁ with h|h
  · exact h
  rcases (P.k_iff _ _).mp h₂ with h'|h'
  · exact P.shift.injective h'
  have hc := congrArg Subtype.val h'
  rw [h,P.shift_val,P.conj_val,P.conj_val,P.shift_val,map_sub,P.anti] at hc
  exact (P.distinct (sub_right_inj.mp hc)).elim

include P in
/-- No translated pencil can have a repeated pair. -/
theorem pair_ne (r : T) (i : J) :
    (D.pair (D.b true - 2 • r) i).1 ≠ (D.pair (D.b true - 2 • r) i).2 := by
  let p := D.pair (D.b true - 2 • r) i
  intro he
  have hf : D.σ p.1 = p.1 := by
    rcases P.types (D.b true - 2 • r) i with h|h
    · exact h.1
    · exact h.1.trans he.symm
  obtain ⟨t,ht⟩ := (D.fixed _).mp hf
  have hs : t+t = D.b true - 2 • r := by
    apply D.inj
    rw [map_add,ht]
    exact (congrArg (p.1 + ·) he).trans (P.sum _ _)
  apply P.odd (t+r)
  rw [add_add_add_comm,hs,← two_nsmul,sub_add_cancel]

/-- Translation turns membership in the shifted divisor into membership
in the original divisor at the correspondingly translated point. -/
theorem translated_mem (r : T) (i : J) (x : Γ) :
    let p := D.pair (D.b true) i
    let p' := D.pair (D.b true - 2 • r) (P.τ r i)
    (x = p.1 ∨ x = p.2) ↔ (x = p'.1 + D.ι r ∨ x = p'.2 + D.ι r) := by
  rcases P.τ_pair r i with h|h
  · simp only [h,translated,sub_add_cancel]
  · simp only [h,translated,Prod.fst_swap,Prod.snd_swap,sub_add_cancel,or_comm]

theorem rat (r : T) (i : J) (t : T) :
    let p := D.pair (D.b true - 2 • r) (P.τ r i)
    P.v (t+r) = i ↔ D.ι t = p.1 ∨ D.ι t = p.2 := by
  simpa only [P.v_mem,map_add,add_left_inj] using
    (P.v_mem (t+r) i).trans (P.translated_mem r i _)

theorem conjugate (r : T) (i : J) (t : Trace D) :
    let p := D.pair (D.b true - 2 • r) (P.τ r i)
    P.k t = i ↔ t.val = p.1 + D.ι r ∨ t.val = p.2 + D.ι r :=
  (P.k_mem t i).trans (P.translated_mem r i _)


private theorem tag_exists (r : T) {x y : Γ} (hs : x+y = D.ι (D.b true))
    (ht : D.σ x = x ∨ D.σ x = y) :
    ∃ w, Rows.tag D (Subtype.val : Trace D → Γ) r w = x := by
  rcases ht with hf|hf
  · obtain ⟨t,rfl⟩ := (D.fixed _).mp hf
    exact ⟨Sum.inl (t-r),congrArg D.ι (sub_add_cancel _ _)⟩
  · have htr : D.tr x = D.b true := D.inj (by rw [D.tr_spec,hf,hs])
    exact ⟨Sum.inr ⟨x,htr⟩,rfl⟩

theorem tags (r : T) (i : J) :
    let p := D.pair (D.b true - 2 • r) (P.τ r i)
    (∃ w, Rows.tag D (Subtype.val : Trace D → Γ) r w = p.1 + D.ι r) ∧
    (∃ w, Rows.tag D (Subtype.val : Trace D → Γ) r w = p.2 + D.ι r) := by
  have hs := P.sum (D.b true) i
  have ht := P.types (D.b true) i
  have h₁ := tag_exists (D:=D) r hs (ht.imp And.left And.left)
  have h₂ := tag_exists (D:=D) r ((add_comm _ _).trans hs) (ht.imp And.right And.right)
  rcases P.τ_pair r i with h|h
  · simpa only [h,translated,sub_add_cancel] using And.intro h₁ h₂
  · simpa only [h,translated,Prod.fst_swap,Prod.snd_swap,sub_add_cancel] using And.intro h₂ h₁

variable [DecidableEq J] [Fintype T] [Fintype (Trace D)]
  {q : ℕ} {u : Rˣ} {S : Type*} [CommRing S]

/-- The character and boundary terms of an actual circle row. -/
theorem total (H : D.Valid q u) (d : T → R) (r : T) (i : J)
    (red : S →+* R) (C : Trace D → S) (hred : ∀ t, red (C t) = (D.χ t.val).val) :
    D.total d true (D.b true - 2 • r) (P.τ r i) =
      (∑ t : T, if i = P.v (t+r) then d (D.b true - 2 • t) else 0) +
      d (r+r) * red (∑ t with P.k t = i, C t) :=
  Rows.total H d true Subtype.val P.v P.k Subtype.val_injective Subtype.property P.odd
    r _ i (P.τ r i) (P.pair_ne _ _) (P.tags r i).1 (P.tags r i).2
    (P.rat r i) (P.conjugate r i) red C hred

end BinarySecant.Pencil
