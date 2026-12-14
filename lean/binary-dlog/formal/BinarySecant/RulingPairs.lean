import BinaryCircle.Ruling

/-!
# The grid divisors cut out by pairs of rulings

The two input divisors have rational point sums. A ruling has
nonrational sum, so it contributes one point from each input divisor.
At least one of those points is not rational. Taking the trace of
their sum then determines the trace of the other as well.
-/

namespace BinarySecant.Tangent

open BinaryCircle.Plane

variable {G K : Type*} [AddCommGroup G] [Field K]
  {σ : G →+ G} {b A r t x y z w : G}

/-- An unordered pair invariant under conjugation. -/
def FixedPair (σ : G →+ G) (x y : G) : Prop :=
  (σ x = x ∧ σ y = y) ∨ (σ x = y ∧ σ y = x)

theorem FixedPair.sum (h : FixedPair σ x y) (ht : t = x ∨ t = y) :
    σ t = t ∨ t + σ t = x + y := by
  rcases ht with rfl | rfl <;> rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,add_comm]

private theorem pick {a d u v : G} (h : four x y z w = four a d u v)
    (h₁ : x+y ≠ a+d) (h₂ : z+w ≠ a+d) :
    ∃ X Z, (X=x ∨ X=y) ∧ (Z=z ∨ Z=w) ∧ X+Z = a+d := by
  have ha : a ∈ four x y z w := by rw [h]; simp [four]
  simp only [four,Multiset.mem_cons,Multiset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · rw [four,four,Multiset.cons_inj_right] at h
    have hd : d ∈ y ::ₘ z ::ₘ {w} := by rw [h]; simp
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hd
    exact ⟨a,d,.inl rfl,hd.resolve_left (fun he => h₁ (by rw [he])),rfl⟩
  · rw [four,four,Multiset.cons_swap x a,Multiset.cons_inj_right] at h
    have hd : d ∈ x ::ₘ z ::ₘ {w} := by rw [h]; simp
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hd
    exact ⟨a,d,.inr rfl,hd.resolve_left (fun he => h₁ (by rw [he,add_comm])),rfl⟩
  · rw [four,four,Multiset.cons_swap y a,Multiset.cons_swap x a,Multiset.cons_inj_right] at h
    have hd : d ∈ x ::ₘ y ::ₘ {w} := by rw [h]; simp
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hd
    exact ⟨d,a,by tauto,.inl rfl,add_comm _ _⟩
  · rw [four,four,← Multiset.cons_zero,Multiset.cons_swap z a,Multiset.cons_swap y a,
      Multiset.cons_swap x a,Multiset.cons_inj_right] at h
    rw [Multiset.cons_zero] at h
    have hd : d ∈ x ::ₘ y ::ₘ {z} := by rw [h]; simp
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hd
    have hn : d ≠ z := fun he => h₂ (by rw [he,add_comm])
    exact ⟨d,a,by tauto,.inr rfl,add_comm _ _⟩

/-- The two characteristic equations for a special grid entry. -/
def Marks (A r x y z w t : G) : Prop :=
  (t-r=x ∨ t-r=y) ∧ (t-A+r=z ∨ t-A+r=w)

private theorem other {u v : G} (h : u+v = z+w) (hu : u=z ∨ u=w) :
    v=z ∨ v=w := by
  rcases hu with rfl|rfl
  · exact .inr (add_left_cancel h)
  exact .inl (add_left_cancel (h.trans (add_comm _ _)))

theorem trace_of_rulings (hb : σ b = b) (ha : σ A = -A) (hn : A ≠ -A) (hr : σ r = r)
    (hs : x+y = b-(r+r)) (ht : z+w = b+(r+r))
    (hu : FixedPair σ x y) (hv : FixedPair σ z w)
    {U V : G} (he : four x y z w = four U (b+A-U) V (b-A-V)) :
    ∃ t, t+σ t = b ∧ Marks A r x y z w t := by
  have hnf : σ (b+A) ≠ b+A := by rw [map_add,hb,ha]; exact fun h => hn (add_left_cancel h).symm
  have h₁ : x+y ≠ b+A := by
    rw [hs]
    intro h
    exact hnf (by rw [← h,map_sub,hb,map_add,hr])
  have h₂ : z+w ≠ b+A := by
    rw [ht]
    intro h
    exact hnf (by rw [← h,map_add,hb,map_add,hr])
  obtain ⟨X,Z,hX,hZ,hXZ⟩ := pick he (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hXZ
  have htr : X+σ X = b-(r+r) := by
    rcases hu.sum hX with hx|hx
    · have hz := (hv.sum hZ).resolve_left (fun h => hnf (by rw [← hXZ,map_add,hx,h]))
      have hZsum := hz.trans ht
      calc
        _ = (X+Z)+σ (X+Z)-(Z+σ Z) := by rw [map_add]; abel
        _ = _ := by rw [hXZ,map_add,hb,ha,hZsum]; abel
    exact hx.trans hs
  refine ⟨X+r,by rw [map_add,hr,add_add_add_comm,htr,sub_add_cancel],?_,?_⟩
  · rwa [add_sub_cancel_right]
  apply other _ hZ
  calc
    _ = X+Z-A+(r+r) := by abel
    _ = _ := by rw [hXZ,add_sub_cancel_right,ht]

private theorem pair_eq {u v : G} (hs : x+y = u+v) (hu : u=x ∨ u=y) :
    ({x,y} : Multiset G) = {u,v} := by
  rcases hu with rfl|rfl
  · rw [add_left_cancel hs]
  rw [add_left_cancel ((add_comm _ _).trans hs),Multiset.pair_comm]

theorem Marks.four_eq (h : Marks A r x y z w t)
    (hs : x+y = b-(r+r)) (ht : z+w = b+(r+r)) :
    four x y z w = four (t-r) (b+A-(t-r)) (b-t-r) (b-A-(b-t-r)) := by
  have hx : ({x,y} : Multiset G) = {t-r,b-t-r} := pair_eq (by rw [hs]; abel) h.1
  have hz : ({z,w} : Multiset G) = {t-A+r,b+A-(t-r)} := pair_eq (by rw [ht]; abel) h.2
  rw [BinaryCircle.Plane.four_eq,hx,hz,← BinaryCircle.Plane.four_eq,
    show b-A-(b-t-r) = t-A+r by abel]
  rw [four,four,← Multiset.cons_zero,
    Multiset.cons_swap (t-A+r) (b+A-(t-r)),Multiset.cons_swap (b-t-r) (b+A-(t-r)),Multiset.cons_zero]


variable [DecidableEq G] [DecidableEq K] [CharP K 2] {D : Covers G K} {B : Raw K}

theorem tangent_iff (hb : σ b = b) (ha : σ A = -A) (hn : A ≠ -A) (hr : σ r = r)
    (hs : x+y = b-(r+r)) (ht : z+w = b+(r+r))
    (hu : FixedPair σ x y) (hv : FixedPair σ z w)
    (left : ∀ U, D.left.mate U = b+A-U) (right : ∀ V, D.right.mate V = b-A-V)
    (hB : B.Nonzero) (h : D.Vanishes B (four x y z w)) :
    B.disc = 0 ↔ ∃ t, t+σ t = b ∧ Marks A r x y z w t := by
  rw [Covers.zero_disc_iff hB h]
  simp only [left,right]
  constructor
  · rintro ⟨U,V,he⟩
    exact trace_of_rulings hb ha hn hr hs ht hu hv he
  rintro ⟨t,_,hm⟩
  exact ⟨_,_,hm.four_eq hs ht⟩

omit [CharP K 2] in
theorem Marks.eval (hm : Marks A r x y z w t)
    (hs : x+y = b-(r+r)) (ht : z+w = b+(r+r))
    (left : ∀ U, D.left.mate U = b+A-U) (right : ∀ V, D.right.mate V = b-A-V)
    (hB : B.Nonzero) (h : D.Vanishes B (four x y z w)) (u v : Option K) :
    B.eval u v = 0 ↔ u = direction (D.left.jet (t-r)).value ∨
      v = direction (D.right.jet (b-t-r)).value := by
  apply Covers.eval_rulings hB h
  rw [left,right]
  exact hm.four_eq hs ht

end BinarySecant.Tangent
