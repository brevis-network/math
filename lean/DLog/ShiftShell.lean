import Mathlib

/-!
# Counting shells of a translated integral lattice

Clear a common denominator once, so the translate is `v + B z` with integral
`v` and `B`. All distances and shell indices below use these scaled units.
Point separation is proved in the ambient coordinates, while parity is
tested on the integer coefficients `z`.
-/

namespace DLog.ShiftShell

open Matrix

abbrev Vec (D : ℕ) := Fin D → ℤ
abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℤ

variable {D : ℕ}

/-- The translated lattice point with coefficient vector `z`. -/
def point (B : Mat D) (v z : Vec D) : Vec D := v + B *ᵥ z

def normSq (x : Vec D) : ℤ := ∑ i, x i ^ 2

/-- Coefficients at squared distance `m + k` from the origin. -/
def shell (B : Mat D) (v : Vec D) (m : ℤ) (k : ℕ) : Set (Vec D) :=
  {z | normSq (point B v z) = m + k}

def parity (z : Vec D) : Fin D → ZMod 2 := fun i => (z i : ZMod 2)

variable {B : Mat D} {v z w : Vec D} {m : ℤ} {k : ℕ}

theorem point_injective (hB : B.det ≠ 0) (v : Vec D) : Function.Injective (point B v) := by
  intro z w h
  exact Matrix.mulVec_injective_of_det_ne_zero hB (add_left_cancel h)

theorem normSq_nonneg (x : Vec D) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A minimum exists since all squared norms are nonnegative integers. -/
theorem exists_minimum (B : Mat D) (v : Vec D) :
    ∃ m : ℤ, (∀ z, m ≤ normSq (point B v z)) ∧ (shell B v m 0).Nonempty := by
  let P (a : ℤ) := ∃ z, normSq (point B v z) = a
  have hbd : ∃ b, ∀ a : ℤ, P a → b ≤ a := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact normSq_nonneg _
  obtain ⟨m, ⟨z, hz⟩, hmin⟩ := Int.exists_least_of_bdd hbd ⟨_, 0, rfl⟩
  exact ⟨m, fun w => hmin _ ⟨w, rfl⟩, z, by simpa [shell] using hz⟩

/-- Equal parity makes the coefficient midpoint integral, even when the
translated lattice is not closed under addition. -/
theorem midpoint (B : Mat D) (v : Vec D) (hp : parity z = parity w) :
    ∃ u : Vec D, z + w = u + u ∧ point B v z + point B v w = point B v u + point B v u := by
  have hd (i : Fin D) : (2 : ℤ) ∣ z i - w i := by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (w i) (z i) 2).mp (congrFun hp i).symm
  choose d hd using hd
  let u : Vec D := d + w
  have hu : z + w = u + u := by
    funext i
    change z i + w i = d i + w i + (d i + w i)
    linarith only [hd i]
  refine ⟨u, hu, ?_⟩
  unfold point
  rw [add_add_add_comm, ← mulVec_add, hu, mulVec_add, add_add_add_comm v v]

private theorem parallelogram (x y : Vec D) :
    normSq (x - y) + normSq (x + y) = 2 * (normSq x + normSq y) := by
  simp only [normSq, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem normSq_double (x : Vec D) : normSq (x + x) = 4 * normSq x := by
  simp only [normSq, Pi.add_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- In each parity class the entire shell has squared diameter at most `4k`.
Only a global lower bound on the squared norm is needed. -/
theorem distance_sq_le (hm : ∀ u, m ≤ normSq (point B v u))
    (hz : z ∈ shell B v m k) (hw : w ∈ shell B v m k) (hp : parity z = parity w) :
    normSq (point B v z - point B v w) ≤ 4 * (k : ℤ) := by
  obtain ⟨u, _, hu⟩ := midpoint B v hp
  have h := parallelogram (point B v z) (point B v w)
  change normSq (point B v z) = m + k at hz
  change normSq (point B v w) = m + k at hw
  rw [hu, normSq_double, hz, hw] at h
  linarith only [h, hm u]

theorem coordinate_sq_le (hm : ∀ u, m ≤ normSq (point B v u))
    (hz : z ∈ shell B v m k) (hw : w ∈ shell B v m k) (hp : parity z = parity w) (i : Fin D) :
    (point B v z i - point B v w i) ^ 2 ≤ 4 * (k : ℤ) := by
  apply le_trans _ (distance_sq_le hm hz hw hp)
  exact Finset.single_le_sum (f := fun j => (point B v z j - point B v w j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- On the nearest shell the parity vector alone distinguishes all points. -/
theorem parity_injOn (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) : Set.InjOn parity (shell B v m 0) := by
  intro z hz w hw hp
  apply hinj
  funext i
  have h := coordinate_sq_le hm hz hw hp i
  simp only [Nat.cast_zero, mul_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- In one coefficient parity class, ambient coordinate differences are
even. Integer division by two therefore halves each difference exactly,
including for negative coordinates. -/
private theorem half_difference (B : Mat D) (v : Vec D) (hp : parity z = parity w) (i : Fin D) :
    point B v z i - point B v w i =
      2 * (point B v z i / 2 - point B v w i / 2) := by
  obtain ⟨u, _, hu⟩ := midpoint B v hp
  have h := congrFun hu i
  simp only [Pi.add_apply] at h
  omega

theorem half_distance_le (hm : ∀ u, m ≤ normSq (point B v u))
    (hz : z ∈ shell B v m k) (hw : w ∈ shell B v m k) (hp : parity z = parity w) (i : Fin D) :
    (point B v z i / 2 - point B v w i / 2).natAbs ≤ Nat.sqrt k := by
  have h := coordinate_sq_le hm hz hw hp i
  rw [half_difference B v hp i, mul_pow] at h
  rw [Nat.le_sqrt, ← Int.ofNat_le, Int.natAbs_mul_self]
  nlinarith only [h]

/-- Encode the coefficient parity and the residue of each halved ambient
coordinate. The modulus is one larger than the largest possible difference. -/
def code (B : Mat D) (v : Vec D) (k : ℕ) (z : Vec D) :
    (Fin D → ZMod 2) × (Fin D → ZMod (Nat.sqrt k + 1)) :=
  (parity z, fun i => ((point B v z i / 2 : ℤ) : ZMod (Nat.sqrt k + 1)))

theorem code_injOn (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (k : ℕ) :
    Set.InjOn (code B v k) (shell B v m k) := by
  intro z hz w hw he
  have hp : parity z = parity w := congrArg Prod.fst he
  apply hinj
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (point B v w i / 2) (point B v z i / 2) (Nat.sqrt k + 1)).mp
    (congrFun (congrArg Prod.snd he) i).symm
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_of_le (half_distance_le hm hz hw hp i))
  apply sub_eq_zero.mp
  rw [half_difference B v hp i, hzero, mul_zero]

theorem shell_finite (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (k : ℕ) : (shell B v m k).Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) (code_injOn hinj hm k)

/-- A shell has at most `2^D` parity classes and at most
`(floor(sqrt(k)) + 1)^D` points in each class. -/
theorem shell_ncard_le_sqrt (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (k : ℕ) :
    (shell B v m k).ncard ≤ 2 ^ D * (Nat.sqrt k + 1) ^ D := by
  have h := Set.ncard_le_ncard_of_injOn (code B v k)
    (fun _ _ => Set.mem_univ _) (code_injOn hinj hm k) Set.finite_univ
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card] using h

theorem nearest_ncard_le (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) :
    (shell B v m 0).ncard ≤ 2 ^ D := by
  simpa using shell_ncard_le_sqrt hinj hm 0

/-- A coarser polynomial bound convenient for summing a geometric tail. -/
theorem shell_ncard_le (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (k : ℕ) :
    (shell B v m k).ncard ≤ 10 ^ D * (k + 1) ^ D :=
  (shell_ncard_le_sqrt hinj hm k).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by decide) D)
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_self k)) D))

/-- With a fixed parity vector, only the second part of the code is needed. -/
theorem parity_shell_ncard_le (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (k : ℕ) (p : Fin D → ZMod 2) :
    {z ∈ shell B v m k | parity z = p}.ncard ≤ (Nat.sqrt k + 1) ^ D := by
  have hi : Set.InjOn (fun z => (code B v k z).2) {z ∈ shell B v m k | parity z = p} := by
    intro z hz w hw he
    exact code_injOn hinj hm k hz.1 hw.1 (Prod.ext (hz.2.trans hw.2.symm) he)
  have h := Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hi Set.finite_univ
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] using h

theorem nearest_parity_subsingleton (hinj : Function.Injective (point B v))
    (hm : ∀ u, m ≤ normSq (point B v u)) (p : Fin D → ZMod 2) :
    {z ∈ shell B v m 0 | parity z = p}.Subsingleton :=
  fun _ hz _ hw => parity_injOn hinj hm hz.1 hw.1 (hz.2.trans hw.2.symm)

/-- In particular the determinant condition on the cleared integer basis
suffices. The minimum is attained and all shells satisfy a common bound. -/
theorem counted_shells (hB : B.det ≠ 0) (v : Vec D) :
    ∃ m : ℤ, (∀ z, m ≤ normSq (point B v z)) ∧ (shell B v m 0).Nonempty ∧
      ∀ k : ℕ, (shell B v m k).Finite ∧ (shell B v m k).ncard ≤ 2 ^ D * (Nat.sqrt k + 1) ^ D := by
  obtain ⟨m, hm, hz⟩ := exists_minimum B v
  have hi := point_injective hB v
  exact ⟨m, hm, hz, fun k => ⟨shell_finite hi hm k, shell_ncard_le_sqrt hi hm k⟩⟩

end DLog.ShiftShell
