import BinaryCircle.Updates

/-!
# Sparsity of the three circle row families

The number of nonzero contributions from the point variables in a
plane row is bounded by the total multiplicity of its section. The
other four summands are scalar entries. Collisions and vanishing
coefficients in the residue ring can only reduce the support.
-/

namespace BinaryCircle

open Finset BinaryLog.Linear

namespace Matrix

variable {J R : Type*} [Fintype J] [CommRing R] [DecidableEq R]

/-- The actual nonzero entries after all coincident terms have been
added and the coefficients have been reduced in R. -/
def locations (f : J → R) : Finset J := univ.filter fun j => f j ≠ 0

@[simp] theorem mem_locations (f : J → R) (j : J) : j ∈ locations f ↔ f j ≠ 0 := by
  simp [locations]

theorem dot_locations (f v : J → R) :
    (∑ j ∈ locations f, f j * v j) = f ⬝ᵥ v := by
  refine sum_subset (subset_univ _) (fun j _ hj => ?_)
  rw [mem_locations, not_not] at hj
  rw [hj, zero_mul]

variable [DecidableEq J]

theorem locations_single (j : J) (a : R) : (locations (Pi.single j a)).card ≤ 1 := by
  have h : locations (Pi.single j a) ⊆ {j} := by
    intro i hi
    by_contra hn
    exact (mem_locations _ _).mp hi (Pi.single_eq_of_ne (mt mem_singleton.mpr hn) _)
  exact (card_le_card h).trans (card_singleton j).le

theorem locations_add (a b : J → R) :
    (locations (a+b)).card ≤ (locations a).card + (locations b).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  by_contra hn
  simp only [mem_union, mem_locations, not_or, not_not] at hn
  exact (mem_locations _ _).mp hi (by rw [Pi.add_apply, hn.1, hn.2, zero_add])

theorem locations_sub (a b : J → R) :
    (locations (a-b)).card ≤ (locations a).card + (locations b).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  by_contra hn
  simp only [mem_union, mem_locations, not_or, not_not] at hn
  exact (mem_locations _ _).mp hi (by rw [Pi.sub_apply, hn.1, hn.2, sub_zero])

variable {T X : Type*} [Fintype T] [Fintype X] [DecidableEq T] [DecidableEq X]

theorem locations_pointRow (T : Type*) [Fintype T] [DecidableEq T]
    (R : Type*) [CommRing R] [DecidableEq R] (j : Bool) (n : X → ℕ) :
    (locations (pointRow (T := T) j (fun x => (n x : R)))).card ≤ ∑ x, n x := by
  let s := univ.filter (fun x => n x ≠ 0)
  have h : locations (pointRow (T := T) j (fun x => (n x : R))) ⊆
      s.image (fun x => Sum.inl (j,x)) := by
    rintro (⟨k,x⟩|t) hc
    · have he := (mem_locations _ _).mp hc
      by_cases hj : j = k
      · subst k
        have hx : n x ≠ 0 := fun hz => he (by simp [pointRow, hz])
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩, rfl⟩
      · exact (he (by simp [pointRow,hj])).elim
    · exact ((mem_locations _ _).mp hc rfl).elim
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [show s = univ.filter (fun x => n x ≠ 0) from rfl, card_filter]
  apply sum_le_sum
  intro x _
  split <;> omega

end Matrix

namespace Data

open _root_.BinaryCircle.Matrix

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [DecidableEq T] [DecidableEq X] [DecidableEq R] [Fintype T] [Fintype X]
  (D : Data T Γ X I R)

theorem theta_support (j : Bool) (t : Γ) : (locations (D.thetaRow j t)).card ≤ 1 :=
  locations_single _ _

theorem total_support (j : Bool) (a : T) (i : I) :
    (locations (D.totalRow j a i)).card ≤ 2 :=
  (locations_add _ _).trans (Nat.add_le_add (D.theta_support j _) (D.theta_support j _))

theorem symmetry_support (a : T) : (locations (D.matrix (.inl a))).card ≤ 2 := by
  change (locations (Pi.single (.inr (-a)) (1:R) - (Pi.single (.inr a) 1 : Cols T X → R))).card ≤ 2
  exact (locations_sub _ _).trans (Nat.add_le_add (locations_single _ _) (locations_single _ _))

theorem fiber_support (j : Bool) (t : Γ) :
    (locations (D.matrix (.inr (.inl (j,t))))).card ≤ 3 := by
  change (locations (Pi.single (.inl (j,D.label j t)) 1 -
    (D.thetaRow j t + D.thetaRow j (D.partner j t)))).card ≤ 3
  exact (locations_sub _ _).trans (Nat.add_le_add (locations_single _ _)
    ((locations_add _ _).trans (Nat.add_le_add (D.theta_support j _) (D.theta_support j _))))

theorem circle_support (j : Bool) (a : T) (i k : I) :
    (locations (D.matrix (.inr (.inr (j,a,i,k))))).card ≤ (∑ x, D.mult j a i k x) + 4 := by
  change (locations (pointRow j (fun x => (D.mult j a i k x : R)) -
    (D.totalRow j (D.b j - a) i + D.totalRow j (D.b j + a) k))).card ≤ _
  exact (locations_sub _ _).trans (Nat.add_le_add (locations_pointRow T R j _)
    ((locations_add _ _).trans (Nat.add_le_add (D.total_support _ _ _) (D.total_support _ _ _))))

theorem sparse (q : ℕ) (hm : ∀ j a i k, ∑ x, D.mult j a i k x = q+1) (r : Rows T Γ I) :
    (locations (D.matrix r)).card ≤ q+5 := by
  rcases r with a|⟨j,t⟩|⟨j,a,i,k⟩
  · exact (D.symmetry_support a).trans (by omega)
  · exact (D.fiber_support j t).trans (by omega)
  · exact (D.circle_support j a i k).trans (by rw [hm])

end Data

namespace Stream

variable {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Number of multiplications executed by the conditional expression
in a sequential `hit` scan. -/
def hitMultiplications (r : Vec m I) (v : Column m I) : ℕ :=
  (v.entries.map fun p => if r p.1 = 0 then 0 else 1).sum

theorem hit_count {cols : List I} (hc : Layout cols) (r : Vec m I)
    {v : Column m I} (hv : Stored cols v) :
    hitMultiplications r v = (Matrix.locations r).card := by
  obtain ⟨x,rfl⟩ := hv
  have he : cols.toFinset = univ := by ext i; simp [hc.cover]
  rw [Matrix.locations, card_filter, ← he, List.sum_toFinset _ hc.nodup]
  simp [hitMultiplications, save, Function.comp_def]

end Stream

namespace Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L))

/-- Each scan of a stored column uses at most q+5 modular products,
including on degenerate circles and ramified fibers. -/
theorem hit_bound (q : ℕ) (hm : ∀ j a i k, ∑ x, D.mult j a i k x = q+1)
    {cols : List (Cols T X)} (hc : Stream.Layout cols)
    (r : Rows T Γ I) {v : Column L (Cols T X)} (hv : Stream.Stored cols v) :
    Stream.hitMultiplications (D.matrix r) v ≤ q+5 :=
  (Stream.hit_count hc _ hv).trans_le (D.sparse q hm r)

end Data

end BinaryCircle
