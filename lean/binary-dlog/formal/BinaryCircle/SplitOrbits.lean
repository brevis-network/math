import BinaryCircle.OddSupport

/-!
# The three orbits of a flag on a split odd bundle

The affine coordinate is measured in units of the chosen nonzero
map from the low to the high line. A rational change of splitting
translates this coordinate, and the two scalar automorphisms give
every nonzero rational dilation. The point at infinity is fixed.
-/

noncomputable section

namespace BinaryCircle

namespace Split

open scoped Classical

variable {k K : Type*} [Field k] [Field K] (ι : k →+* K)

/-- The linear map obtained from a point outside the base field. -/
def coordinates (x : K) (p : k × k) : K := ι p.1 * x + ι p.2

theorem coordinates_injective {x : K} (hx : x ∉ Set.range ι) :
    Function.Injective (coordinates ι x) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change ι a * x + ι b = ι c * x + ι d at he
  have ha : a = c := by
    by_contra hn
    apply hx
    refine ⟨(d-b)/(a-c),?_⟩
    rw [map_div₀,map_sub,div_eq_iff ((map_ne_zero_iff _ ι.injective).mpr
      (sub_ne_zero.mpr hn)),map_sub]
    linear_combination -he
  subst c
  exact Prod.ext rfl (ι.injective (add_left_cancel he))

/-- Membership in the base field is invariant under this action. -/
theorem rational_iff (u : kˣ) (b : k) (x : K) :
    ι u.val * x + ι b ∈ Set.range ι ↔ x ∈ Set.range ι := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨(v-b)/u.val,?_⟩
    rw [map_div₀,map_sub,hv,add_sub_cancel_right,mul_div_cancel_left₀ _
      ((map_ne_zero_iff _ ι.injective).mpr u.ne_zero)]
  · rintro ⟨v,rfl⟩
    exact ⟨u.val * v + b,by rw [map_add,map_mul]⟩

/-- The point at infinity, the rational affine line and its complement. -/
def kind (z : Option K) : Option Bool :=
  z.map (fun x => decide (x ∈ Set.range ι))

def turn (u : kˣ) (b : k) (z : Option K) : Option K :=
  z.map (fun x => ι u.val * x + ι b)

theorem kind_turn (u : kˣ) (b : k) (z : Option K) :
    kind ι (turn ι u b z) = kind ι z := by
  cases z <;> simp only [kind,turn,Option.map_none,Option.map_some,rational_iff]

variable [Fintype k] [Fintype K] (card : Fintype.card K = Fintype.card k ^ 2)

include card in
theorem coordinates_bijective {x : K} (hx : x ∉ Set.range ι) :
    Function.Bijective (coordinates ι x) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coordinates_injective ι hx,?_⟩
  rw [Fintype.card_prod,card,sq]

include card in
theorem outside {x y : K} (hx : x ∉ Set.range ι) (hy : y ∉ Set.range ι) :
    ∃ u : kˣ, ∃ b : k, ι u.val * x + ι b = y := by
  obtain ⟨⟨a,b⟩,hab⟩ := (coordinates_bijective ι card hx).surjective y
  change ι a * x + ι b = y at hab
  have ha : a ≠ 0 := by
    rintro rfl
    exact hy ⟨b,by simpa using hab⟩
  exact ⟨Units.mk0 a ha,b,hab⟩

include card in
/-- These three labels are a complete orbit invariant. -/
theorem same_iff (x y : Option K) :
    kind ι x = kind ι y ↔ ∃ u : kˣ, ∃ b : k, turn ι u b x = y := by
  constructor
  · intro he
    cases x with
    | none =>
      cases y with
      | none => exact ⟨1,0,rfl⟩
      | some y => cases he
    | some x =>
      cases y with
      | none => cases he
      | some y =>
        have hxy : x ∈ Set.range ι ↔ y ∈ Set.range ι := by simpa [kind] using he
        by_cases hx : x ∈ Set.range ι
        · obtain ⟨b,hb⟩ := hxy.mp hx
          obtain ⟨a,rfl⟩ := hx
          refine ⟨1,b-a,?_⟩
          simp [turn,hb,sub_eq_add_neg,add_left_comm]
        · obtain ⟨u,b,hu⟩ := outside ι card hx (mt hxy.mpr hx)
          exact ⟨u,b,congrArg some hu⟩
  · rintro ⟨u,b,rfl⟩
    exact (kind_turn ι u b _).symm

end Split

end BinaryCircle
