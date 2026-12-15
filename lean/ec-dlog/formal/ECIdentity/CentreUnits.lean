import ECIdentity.NodalPrimes

/-!
# Nodal center parameters over a common ring

Only the positive integers up to the seed bound need to be invertible.
Both branches are defined as units before mapping to any field. In
particular no fraction field, domain condition or choice of characteristic
is required for the equations of the centers.
-/

noncomputable section

namespace ECIdentity.CentreUnits

def Good (ι R : Type*) [Fintype ι] [CommRing R] : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ NodalPrimes.floorBound ι → IsUnit (n : R)

variable {ι R : Type*} [Fintype ι] [CommRing R]

theorem Good.map {S : Type*} [CommRing S] (h : Good ι R) (f : R →+* S) : Good ι S := by
  intro n hn hb
  simpa only [map_natCast] using (h n hn hb).map f

theorem good_charZero (ι K : Type*) [Fintype ι] [Field K] [CharZero K] : Good ι K :=
  fun _ hn _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')

theorem good_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : NodalPrimes.floorBound ι < ℓ) :
    Good ι (ZMod ℓ) :=
  fun _ hn hb => isUnit_iff_ne_zero.mpr (NodalPrimes.cast_nonzero (hb.trans_lt hℓ) hn)

variable (s : NodalPrimes.Seeds ι) (h : Good ι R)

theorem cast_center (i : ι) :
    (s.centers i : R) = (s.seed i : R) * ((s.seed i : R) - 1) := by
  simp only [NodalPrimes.Seeds.centers, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]

private theorem seed_bound (i : ι) : 2 * s.seed i ≤ NodalPrimes.floorBound ι := by
  have hb : s.seed i ≤ NodalPrimes.top ι := s.bounded i
  unfold NodalPrimes.floorBound
  nlinarith

include h

theorem seed_unit (i : ι) : IsUnit (s.seed i : R) := by
  have hb := seed_bound s i
  exact h _ (s.prime i).pos (by omega)

theorem pred_unit (i : ι) : IsUnit ((s.seed i : R) - 1) := by
  have hb := seed_bound s i
  have hp := (s.prime i).one_lt
  have hu := h (s.seed i - 1) (by omega) (by omega)
  rwa [Nat.cast_sub hp.le, Nat.cast_one] at hu

theorem slope_unit (i : ι) : IsUnit (2 * (s.seed i : R) - 1) := by
  have hb := seed_bound s i
  have hp := (s.prime i).one_lt
  have hu := h (2 * s.seed i - 1) (by omega) (by omega)
  rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hu

theorem center_unit (i : ι) : IsUnit (s.centers i : R) := by
  rw [cast_center]
  exact (seed_unit s h i).mul (pred_unit s h i)

theorem derivative (i : ι) :
    IsUnit ((s.seed i : R) * ((s.seed i : R) - 1) * (2 * (s.seed i : R) - 1)) :=
  ((seed_unit s h i).mul (pred_unit s h i)).mul (slope_unit s h i)

theorem separated {i j : ι} (hij : i ≠ j) :
    IsUnit ((s.centers j : R) - (s.centers i : R)) := by
  rw [s.centers_nat, s.centers_nat, Int.cast_natCast, Int.cast_natCast]
  have hi := s.size i
  have hj := s.size j
  rcases lt_or_gt_of_ne (s.xi_injective.ne hij) with hlt | hgt
  · have hu := h (s.xi j - s.xi i) (by omega) (by unfold NodalPrimes.floorBound; omega)
    rwa [Nat.cast_sub hlt.le] at hu
  · have hu := h (s.xi i - s.xi j) (by omega) (by unfold NodalPrimes.floorBound; omega)
    rw [Nat.cast_sub hgt.le] at hu
    simpa only [neg_sub] using hu.neg

/-- The positive branch is `(λ-1)/λ` and the other branch is its inverse. -/
def node (s : NodalPrimes.Seeds ι) (h : Good ι R) (i : ι) (e : Bool) : Rˣ :=
  if e then (pred_unit s h i).unit * (seed_unit s h i).unit⁻¹
  else (seed_unit s h i).unit * (pred_unit s h i).unit⁻¹

omit h in
private theorem ratio_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    (ha.unit * hb.unit⁻¹).val * b = a := by
  change (ha.unit * hb.unit⁻¹).val * hb.unit.val = ha.unit.val
  rw [← Units.val_mul, inv_mul_cancel_right]

theorem node_mul (i : ι) (e : Bool) :
    (node s h i e).val * (if e then (s.seed i : R) else (s.seed i : R) - 1) =
      (if e then (s.seed i : R) - 1 else (s.seed i : R)) := by
  cases e
  · exact ratio_mul (seed_unit s h i) (pred_unit s h i)
  · exact ratio_mul (pred_unit s h i) (seed_unit s h i)

omit h in
private theorem ratio_eq {a b u : R} (hu : u*b = a) (hd : (b-a)^2 = 1) :
    (1-u)^2 * (a*b) = u := by
  rw [← hu] at hd ⊢
  calc
    _ = (b-u*b)^2 * u := by ring
    _ = u := by rw [hd, one_mul]

theorem node_eq (i : ι) (e : Bool) :
    (1 - (node s h i e).val)^2 * (s.centers i : R) = (node s h i e).val := by
  rw [cast_center]
  cases e
  · exact ratio_eq (node_mul s h i false) (by ring)
  · rw [mul_comm (s.seed i : R)]
    exact ratio_eq (node_mul s h i true) (by ring)

theorem node_simple (i : ι) (e : Bool) : IsUnit (1 + (node s h i e).val) := by
  apply isUnit_of_mul_isUnit_left (y := if e then (s.seed i : R) else (s.seed i : R) - 1)
  rw [add_mul, one_mul, node_mul]
  have hs := slope_unit s h i
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    convert hs using 1 <;> ring

theorem node_field {K : Type*} [Field K] (f : R →+* K) (i : ι) (e : Bool) :
    f (node s h i e).val = NodalDet.branchParameter (s.seed i : K) e := by
  have he := congrArg f (node_mul s h i e)
  cases e
  · have hd : (s.seed i : K) - 1 ≠ 0 := by
      simpa only [map_sub, map_one, map_natCast] using ((pred_unit s h i).map f).ne_zero
    apply (eq_div_iff hd).mpr
    simpa only [Bool.false_eq_true, if_false, map_mul, map_sub, map_one, map_natCast] using he
  · have hd : (s.seed i : K) ≠ 0 := by
      simpa only [map_natCast] using ((seed_unit s h i).map f).ne_zero
    apply (eq_div_iff hd).mpr
    simpa only [if_true, map_mul, map_sub, map_one, map_natCast] using he

/-- Both exceptional signs are separated already over the common ring. -/
theorem node_regular (i : ι) (e : Bool) : IsUnit (1 - (node s h i e).val) := by
  have hu : IsUnit ((1 - (node s h i e).val)^2 * (s.centers i : R)) := by
    rw [node_eq]
    exact (node s h i e).isUnit
  rw [sq] at hu
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)

theorem node_inverse (i : ι) (e : Bool) : node s h i (!e) = (node s h i e)⁻¹ := by
  cases e <;> simp [node]

/-- The cleared nodal difference gives both distinctness and separation
from the inverse branch without dividing in the ambient ring. -/
theorem node_pair {i j : ι} (hij : i ≠ j) (e d : Bool) :
    IsUnit ((node s h j d).val - (node s h i e).val) ∧
      IsUnit (1 - (node s h i e).val * (node s h j d).val) := by
  let u := (node s h i e).val
  let v := (node s h j d).val
  have he : (v-u)*(1-u*v) =
      (1-u)^2 * (1-v)^2 * ((s.centers j : R) - (s.centers i : R)) := by
    calc
      _ = (1-u)^2 * v - (1-v)^2 * u := by ring
      _ = (1-u)^2 * ((1-v)^2 * (s.centers j : R)) -
          (1-v)^2 * ((1-u)^2 * (s.centers i : R)) := by
        unfold u v
        rw [node_eq, node_eq]
      _ = _ := by ring
  have hu : IsUnit ((v-u)*(1-u*v)) := by
    rw [he]
    exact (((node_regular s h i e).pow 2).mul ((node_regular s h j d).pow 2)).mul
      (separated s h hij)
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

end ECIdentity.CentreUnits

#print axioms ECIdentity.CentreUnits.Good.map
#print axioms ECIdentity.CentreUnits.good_charZero
#print axioms ECIdentity.CentreUnits.good_zmod
#print axioms ECIdentity.CentreUnits.cast_center
#print axioms ECIdentity.CentreUnits.seed_unit
#print axioms ECIdentity.CentreUnits.pred_unit
#print axioms ECIdentity.CentreUnits.slope_unit
#print axioms ECIdentity.CentreUnits.center_unit
#print axioms ECIdentity.CentreUnits.derivative
#print axioms ECIdentity.CentreUnits.separated
#print axioms ECIdentity.CentreUnits.node_mul
#print axioms ECIdentity.CentreUnits.node_eq
#print axioms ECIdentity.CentreUnits.node_simple
#print axioms ECIdentity.CentreUnits.node_field
#print axioms ECIdentity.CentreUnits.node_regular
#print axioms ECIdentity.CentreUnits.node_inverse
#print axioms ECIdentity.CentreUnits.node_pair
