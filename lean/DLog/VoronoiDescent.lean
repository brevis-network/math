import Mathlib

/-!
# Voronoi inequalities from shortest parity representatives

The basis consists of the columns of an integral nonsingular matrix.
We work in coefficient space, so parity and congruence modulo three are
coordinatewise. Targets may lie in any linearly ordered field, including
the rationals and the reals.
-/

namespace DLog.VoronoiDescent

open Matrix

abbrev Basis (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Coeff (n : ℕ) := Fin n → ℤ
abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
abbrev Class (n k : ℕ) := Fin n → ZMod k

variable {n : ℕ} {B : Basis n}

def residue (k : ℕ) (z : Coeff n) : Class n k := fun i => (z i : ZMod k)

@[simp] theorem residue_zero (k : ℕ) : residue k (0 : Coeff n) = 0 := by
  ext i
  simp [residue]

theorem residue_difference {k : ℕ} {z w : Coeff n} (h : residue k z = residue k w) :
    ∃ t : Coeff n, z = w + k • t := by
  have he (i : Fin n) : (k : ℤ) ∣ z i - w i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h.symm i)
  choose t ht using he
  refine ⟨t, ?_⟩
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  exact sub_eq_iff_eq_add'.mp (ht i)

/-- Discrete squared length, used for well-founded induction. -/
def lengthSq (B : Basis n) (z : Coeff n) : ℕ :=
  ((B *ᵥ z) ⬝ᵥ (B *ᵥ z)).toNat

theorem lengthSq_int (B : Basis n) (z : Coeff n) :
    (lengthSq B z : ℤ) = (B *ᵥ z) ⬝ᵥ (B *ᵥ z) :=
  Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

@[simp] theorem lengthSq_zero (B : Basis n) : lengthSq B 0 = 0 := by
  simp [lengthSq]

theorem lengthSq_pos (hb : B.det ≠ 0) {z : Coeff n} (hz : z ≠ 0) :
    0 < lengthSq B z := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := lengthSq_int B z
  rw [h, Nat.cast_zero] at he
  exact hz (mulVec_injective_of_det_ne_zero hb
    ((dotProduct_self_eq_zero.mp he.symm).trans (mulVec_zero B).symm))

theorem parallelogram (B : Basis n) (a b : Coeff n) :
    lengthSq B (a + b) + lengthSq B (a - b) = 2 * (lengthSq B a + lengthSq B b) := by
  apply Int.ofNat_inj.mp
  push_cast
  simp only [lengthSq_int, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

/-- Any minimizer may be chosen in a class with ties. -/
structure Representatives (B : Basis n) where
  rep : Class n 2 → Coeff n
  class_eq : ∀ r, residue 2 (rep r) = r
  shortest : ∀ z, lengthSq B (rep (residue 2 z)) ≤ lengthSq B z
  zero : rep 0 = 0

theorem representatives_exist (hb : B.det ≠ 0) : Nonempty (Representatives B) := by
  classical
  have hs (r : Class n 2) : ∃ m : ℕ, ∃ z : Coeff n, residue 2 z = r ∧ lengthSq B z = m := by
    let z : Coeff n := fun i => (r i).val
    refine ⟨_, z, ?_, rfl⟩
    funext i
    simp [residue, z]
  choose rep hrep hlen using fun r => Nat.find_spec (hs r)
  have hmin (z : Coeff n) : lengthSq B (rep (residue 2 z)) ≤ lengthSq B z := by
    rw [hlen]
    exact Nat.find_min' (hs _) ⟨z, rfl, rfl⟩
  refine ⟨rep, hrep, hmin, ?_⟩
  by_contra h
  have h0 := hmin 0
  rw [residue_zero, lengthSq_zero] at h0
  exact (lengthSq_pos hb h).not_ge h0

/-- Both signs are tested. The zero vector is not a descent candidate. -/
def Representatives.entries (R : Representatives B) : Finset (Coeff n) :=
  ((Finset.univ.image R.rep) ∪ (Finset.univ.image fun r => -R.rep r)).erase 0

theorem Representatives.mem_entries (R : Representatives B) (z : Coeff n) :
    z ∈ R.entries ↔ z ≠ 0 ∧ ((∃ r, R.rep r = z) ∨ ∃ r, -R.rep r = z) := by
  simp [entries]

theorem Representatives.card_entries (R : Representatives B) :
    R.entries.card ≤ 2 * 2 ^ n := by
  refine (Finset.card_erase_le ..).trans ((Finset.card_union_le ..).trans ?_)
  have hc : Fintype.card (Class n 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [two_mul, ← hc, ← Finset.card_univ]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- A missing vector splits into two nonzero, strictly shorter lattice
vectors with total squared length at most the original squared length. -/
theorem Representatives.split (R : Representatives B) (hb : B.det ≠ 0)
    {z : Coeff n} (hz : z ≠ 0) (hmiss : z ∉ R.entries) :
    ∃ a b : Coeff n, z = a + b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      lengthSq B a + lengthSq B b ≤ lengthSq B z ∧
      lengthSq B a < lengthSq B z ∧ lengthSq B b < lengthSq B z := by
  let u := R.rep (residue 2 z)
  obtain ⟨b, hbz⟩ := residue_difference (R.class_eq (residue 2 z)).symm
  let a := u + b
  have he : z = a + b := by
    rw [hbz, two_smul, ← add_assoc]
  have hu : u = a - b := by simp [a]
  have ha : a ≠ 0 := by
    intro h
    apply hmiss
    refine (R.mem_entries z).mpr ⟨hz, Or.inr ⟨residue 2 z, ?_⟩⟩
    change -u = z
    rw [he, hu, h]
    simp
  have hb' : b ≠ 0 := by
    intro h
    apply hmiss
    refine (R.mem_entries z).mpr ⟨hz, Or.inl ⟨residue 2 z, ?_⟩⟩
    change u = z
    rw [he, hu, h]
    simp
  have hmin : lengthSq B u ≤ lengthSq B z := R.shortest z
  have hp := parallelogram B a b
  rw [← he, ← hu] at hp
  have hpa := lengthSq_pos hb ha
  have hpb := lengthSq_pos hb hb'
  exact ⟨a, b, he, ha, hb', by omega, by omega, by omega⟩

section Geometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def point (K : Type*) [Field K] (B : Basis n) (z : Coeff n) : Vec K n :=
  fun i => ((B *ᵥ z) i : K)

def normSq (x : Vec K n) : K := x ⬝ᵥ x

theorem normSq_nonneg (x : Vec K n) : 0 ≤ normSq x := by
  rw [normSq, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

@[simp] theorem point_zero (K : Type*) [Field K] (B : Basis n) : point K B 0 = 0 := by
  funext i
  simp [point]

theorem point_add (K : Type*) [Field K] (B : Basis n) (z w : Coeff n) :
    point K B (z + w) = point K B z + point K B w := by
  funext i
  simp [point, mulVec_add]

theorem point_sub (K : Type*) [Field K] (B : Basis n) (z w : Coeff n) :
    point K B (z - w) = point K B z - point K B w := by
  funext i
  simp [point, mulVec_sub]

theorem point_neg (K : Type*) [Field K] (B : Basis n) (z : Coeff n) :
    point K B (-z) = -point K B z := by
  funext i
  simp [point, mulVec_neg]

theorem point_nsmul (K : Type*) [Field K] (B : Basis n) (k : ℕ) (z : Coeff n) :
    point K B (k • z) = (k : K) • point K B z := by
  unfold point
  rw [mulVec_smul]
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, smul_eq_mul]

theorem lengthSq_cast (K : Type*) [Field K] (B : Basis n) (z : Coeff n) :
    (lengthSq B z : K) = normSq (point K B z) := by
  rw [← Int.cast_natCast, lengthSq_int]
  simp [normSq, point, dotProduct]

theorem point_pos (hb : B.det ≠ 0) {z : Coeff n} (hz : z ≠ 0) :
    0 < normSq (point K B z) := by
  rw [← lengthSq_cast]
  exact_mod_cast lengthSq_pos hb hz

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem normSq_sub (x y : Vec K n) :
    normSq (x - y) = normSq x - 2 * (x ⬝ᵥ y) + normSq y := by
  simp only [normSq, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem normSq_add (x y : Vec K n) :
    normSq (x + y) = normSq x + 2 * (x ⬝ᵥ y) + normSq y := by
  simp only [normSq, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  ring

/-- The closed cell scaled by a nonnegative factor `r`. -/
def Cell (B : Basis n) (r : K) (x : Vec K n) : Prop :=
  ∀ z : Coeff n, 2 * (x ⬝ᵥ point K B z) ≤ r * normSq (point K B z)

variable {r s : K} {x y : Vec K n}

theorem Cell.mono (hx : Cell B r x) (hrs : r ≤ s) : Cell B s x :=
  fun z => (hx z).trans (mul_le_mul_of_nonneg_right hrs (normSq_nonneg _))

theorem Cell.scale (hx : Cell B r x) (hs : 0 ≤ s) : Cell B (s * r) (s • x) := by
  intro z
  rw [smul_dotProduct, smul_eq_mul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx z) hs

/-- Membership of the unit cell is precisely optimality of the origin. -/
theorem cell_one_iff : Cell B (1 : K) x ↔
    ∀ z : Coeff n, normSq x ≤ normSq (x - point K B z) := by
  unfold Cell
  apply forall_congr'
  intro z
  rw [normSq_sub, one_mul]
  constructor <;> intro h <;> linarith

/-- The finite parity list gives all the inequalities for every
nonnegative scale. No uniqueness of a shortest representative is used. -/
theorem Representatives.cover (R : Representatives B) (hb : B.det ≠ 0)
    (hr : 0 ≤ r)
    (tested : ∀ z ∈ R.entries, 2 * (x ⬝ᵥ point K B z) ≤ r * normSq (point K B z)) :
    Cell B r x := by
  intro z
  induction z using (measure (lengthSq B)).wf.induction with
  | h z ih =>
    by_cases hz : z = 0
    · simp [hz, normSq]
    by_cases hmem : z ∈ R.entries
    · exact tested z hmem
    obtain ⟨a, b, he, _, _, hsum, ha, hb'⟩ := R.split hb hz hmem
    have hle : normSq (point K B a) + normSq (point K B b) ≤ normSq (point K B z) := by
      simp only [← lengthSq_cast]
      exact_mod_cast hsum
    calc
      2 * (x ⬝ᵥ point K B z) =
          2 * (x ⬝ᵥ point K B a) + 2 * (x ⬝ᵥ point K B b) := by
        rw [he, point_add, dotProduct_add, mul_add]
      _ ≤ r * (normSq (point K B a) + normSq (point K B b)) := by
        rw [mul_add]
        exact add_le_add (ih a ha) (ih b hb')
      _ ≤ r * normSq (point K B z) := mul_le_mul_of_nonneg_left hle hr

theorem Representatives.cell_iff (R : Representatives B) (hb : B.det ≠ 0) (hr : 0 ≤ r) :
    Cell B r x ↔
    ∀ z ∈ R.entries, 2 * (x ⬝ᵥ point K B z) ≤ r * normSq (point K B z) :=
  ⟨fun h z _ => h z, R.cover hb hr⟩


/-- Crossing a tight inequality preserves the same cell whenever the
scale is at least one. Apply the old bound to `w` or to `z + w`
according to the sign of their inner product. -/
theorem Cell.move (hx : Cell B r x) (hr : 1 ≤ r) {z : Coeff n}
    (he : 2 * (x ⬝ᵥ point K B z) = r * normSq (point K B z)) :
    Cell B r (x - point K B z) := by
  intro w
  rw [sub_dotProduct]
  rcases le_total 0 (point K B z ⬝ᵥ point K B w) with hw | hw
  · linarith only [hx w, hw]
  · have h := hx (z + w)
    rw [point_add, dotProduct_add, normSq_add] at h
    have hc := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hw
    linarith only [h, he, hc]

/-- A nonzero tight vector strictly decreases the squared distance when
the scale exceeds one. The zero vector could never give strict descent. -/
theorem normSq_move_lt (hb : B.det ≠ 0) (hr : 1 < r) {z : Coeff n} (hz : z ≠ 0)
    (he : 2 * (x ⬝ᵥ point K B z) = r * normSq (point K B z)) :
    normSq (x - point K B z) < normSq x := by
  rw [normSq_sub, he]
  have hp : 0 < normSq (point K B z) := point_pos hb hz
  linarith only [mul_pos (sub_pos.mpr hr) hp]

def score (B : Basis n) (x : Vec K n) (z : Coeff n) : K :=
  2 * (x ⬝ᵥ point K B z) / normSq (point K B z)

theorem score_le_iff (hb : B.det ≠ 0) {z : Coeff n} (hz : z ≠ 0) :
    score B x z ≤ r ↔ 2 * (x ⬝ᵥ point K B z) ≤ r * normSq (point K B z) :=
  div_le_iff₀ (point_pos hb hz)

theorem score_tight (hb : B.det ≠ 0) {z : Coeff n} (hz : z ≠ 0) :
    2 * (x ⬝ᵥ point K B z) = score B x z * normSq (point K B z) :=
  (div_mul_cancel₀ _ (point_pos hb hz).ne').symm

/-- A maximizer among the finite signed representatives. -/
def Best (R : Representatives B) (x : Vec K n) (z : Coeff n) : Prop :=
  z ∈ R.entries ∧ ∀ w ∈ R.entries, score B x w ≤ score B x z

omit [IsStrictOrderedRing K] in
theorem Best.nonzero {R : Representatives B} {z : Coeff n} (hz : Best R x z) : z ≠ 0 :=
  ((R.mem_entries z).mp hz.1).1

theorem Best.cell {R : Representatives B} (hb : B.det ≠ 0) {z : Coeff n}
    (hz : Best R x z) (hr : 0 ≤ score B x z) : Cell B (score B x z) x := by
  apply R.cover hb hr
  exact fun w hw => (score_le_iff hb ((R.mem_entries w).mp hw).1).mp (hz.2 w hw)

theorem Best.descent {R : Representatives B} (hb : B.det ≠ 0) {z : Coeff n}
    (hz : Best R x z) (hr : 1 < score B x z) :
    Cell B (score B x z) (x - point K B z) ∧ normSq (x - point K B z) < normSq x :=
  ⟨(hz.cell hb (zero_le_one.trans hr.le)).move hr.le (score_tight hb hz.nonzero),
    normSq_move_lt hb hr hz.nonzero (score_tight hb hz.nonzero)⟩

theorem Representatives.progress (R : Representatives B) (hb : B.det ≠ 0)
    (hx : Cell B 2 x) (hnot : ¬ Cell B 1 x) :
    ∃ z, Best R x z ∧ 1 < score B x z ∧ score B x z ≤ 2 ∧
      Cell B (score B x z) (x - point K B z) ∧ normSq (x - point K B z) < normSq x := by
  have hbad : ¬ ∀ w ∈ R.entries, score B x w ≤ 1 := by
    intro h
    apply hnot
    exact R.cover hb zero_le_one fun w hw =>
      (score_le_iff hb ((R.mem_entries w).mp hw).1).mp (h w hw)
  push Not at hbad
  obtain ⟨w, hw, hw'⟩ := hbad
  obtain ⟨z, hz, hmax⟩ := R.entries.exists_max_image (score B x) ⟨w, hw⟩
  have hbest : Best R x z := ⟨hz, hmax⟩
  have hr := hw'.trans_le (hmax _ hw)
  exact ⟨z, hbest, hr, (score_le_iff hb hbest.nonzero).mpr (hx z), hbest.descent hb hr⟩

/-- The two inequalities at the endpoints of a displacement `3u`
rule out every nonzero such displacement in the doubled cell. -/
theorem no_triple (hb : B.det ≠ 0) (hx : Cell B 2 x) (u : Coeff n)
    (hy : Cell B 2 (x + (3 : K) • point K B u)) : u = 0 := by
  by_contra hu
  have hp : 0 < normSq (point K B u) := point_pos hb hu
  have h₁ := hx (-u)
  have h₂ := hy u
  rw [point_neg, dotProduct_neg] at h₁
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h₂
  simp only [normSq, neg_dotProduct, dotProduct_neg, neg_neg] at h₁ h₂ hp
  linarith

/-- Coefficients indexing the part of a shifted lattice in the doubled cell. -/
def indices (B : Basis n) (x : Vec K n) : Set (Coeff n) :=
  {z | Cell B 2 (x + point K B z)}

theorem residue_three_injective (hb : B.det ≠ 0) (x : Vec K n) :
    Set.InjOn (residue 3) (indices B x) := by
  intro z hz w hw h
  obtain ⟨u, hu⟩ := residue_difference h
  change Cell B 2 (x + point K B z) at hz
  rw [hu, point_add, point_nsmul, ← add_assoc] at hz
  have hzero := no_triple hb (x := x + point K B w) hw u (by simpa using hz)
  rw [hu, hzero, smul_zero, add_zero]

theorem indices_bound (hb : B.det ≠ 0) (x : Vec K n) :
    (indices B x).Finite ∧ (indices B x).ncard ≤ 3 ^ n := by
  have hi := residue_three_injective hb x
  have hm : Set.MapsTo (residue 3) (indices B x) Set.univ := fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn hm hi Set.finite_univ, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn (residue 3) (fun _ _ => Set.mem_univ _) hi).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- In the original point space, every coset of the lattice contains
at most `3^n` points in the closed doubled Voronoi cell. -/
theorem coset_bound (hb : B.det ≠ 0) (x : Vec K n) :
    let S := {y | Cell B 2 y ∧ ∃ z, y = x + point K B z}
    S.Finite ∧ S.ncard ≤ 3 ^ n := by
  let f := fun z => x + point K B z
  have hsub : {y | Cell B 2 y ∧ ∃ z, y = x + point K B z} ⊆ f '' indices B x := by
    rintro _ ⟨hy, z, rfl⟩
    exact ⟨z, hy, rfl⟩
  obtain ⟨hf, hc⟩ := indices_bound hb x
  have hi := hf.image f
  exact ⟨hi.subset hsub, (Set.ncard_le_ncard hsub hi).trans ((Set.ncard_image_le hf).trans hc)⟩

end Geometry

section Walk

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y : Vec K n}

/-- Any violating vector tight at the maximal scale may be used. -/
def Move (B : Basis n) (x y : Vec K n) : Prop :=
  ∃ z, z ≠ 0 ∧ 1 < score B x z ∧ Cell B (score B x z) x ∧ y = x - point K B z

theorem Best.move {R : Representatives B} (hb : B.det ≠ 0) {z : Coeff n}
    (hz : Best R x z) (hr : 1 < score B x z) : Move B x (x - point K B z) :=
  ⟨z, hz.nonzero, hr, hz.cell hb (zero_le_one.trans hr.le), rfl⟩

theorem Move.decreases (hb : B.det ≠ 0) (hm : Move B x y) : normSq y < normSq x := by
  obtain ⟨z, hz, hr, _, rfl⟩ := hm
  exact normSq_move_lt hb hr hz (score_tight hb hz)

theorem Move.preserves (hb : B.det ≠ 0) (hm : Move B x y) {r : K}
    (hx : Cell B r x) : Cell B r y := by
  obtain ⟨z, hz, hr, hs, rfl⟩ := hm
  exact (hs.move hr.le (score_tight hb hz)).mono ((score_le_iff hb hz).mpr (hx z))

omit [IsStrictOrderedRing K] in
theorem Move.sameCoset (hm : Move B x y) {x₀ : Vec K n}
    (h : ∃ z, x = x₀ + point K B z) : ∃ z, y = x₀ + point K B z := by
  obtain ⟨w, _, _, _, rfl⟩ := hm
  obtain ⟨z, rfl⟩ := h
  exact ⟨z - w, by rw [point_sub, ← add_sub_assoc]⟩

theorem closest_of_cell (hy : Cell B 1 y) (h : ∃ z, y = x + point K B z) :
    ∃ z, y = x - point K B z ∧ ∀ w, normSq y ≤ normSq (x - point K B w) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨-z, by rw [point_neg, sub_neg_eq_add], fun w => ?_⟩
  have hw := cell_one_iff.mp hy (w + z)
  rwa [point_add, add_sub_add_right_eq_sub] at hw

theorem walk_invariant (hb : B.det ≠ 0) (p : ℕ → Vec K n) {k : ℕ}
    (h₀ : Cell B 2 (p 0)) (hm : ∀ i < k, Move B (p i) (p (i + 1))) :
    Cell B 2 (p k) ∧ ∃ z, p k = p 0 + point K B z := by
  induction k with
  | zero => exact ⟨h₀, 0, by simp⟩
  | succ k ih =>
    obtain ⟨hc, hz⟩ := ih (fun i hi => hm i (by omega))
    have h := hm k (by omega)
    exact ⟨h.preserves hb hc, h.sameCoset hz⟩

/-- Strict decrease makes all visited points distinct, including the
initial point. This holds for every possible sequence of tied choices. -/
theorem walk_bound (hb : B.det ≠ 0) (p : ℕ → Vec K n) {k : ℕ}
    (h₀ : Cell B 2 (p 0)) (hm : ∀ i < k, Move B (p i) (p (i + 1))) :
    k + 1 ≤ 3 ^ n := by
  let f : Fin (k + 1) → Vec K n := fun i => p i.val
  have hd : StrictAnti (fun i => normSq (f i)) :=
    Fin.strictAnti_iff_succ_lt.mpr fun i => (hm i.val i.isLt).decreases hb
  have hi : Function.Injective f :=
    fun _ _ he => hd.injective (congrArg normSq he)
  obtain ⟨hs, hc⟩ := coset_bound hb (p 0)
  have ht : ∀ i ∈ (Set.univ : Set (Fin (k + 1))),
      f i ∈ {y | Cell B 2 y ∧ ∃ z, y = p 0 + point K B z} :=
    fun i _ => walk_invariant hb p (k := i.val) h₀ fun j hj => hm j (by omega)
  have h := Set.ncard_le_ncard_of_injOn f ht hi.injOn hs
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.trans hc

/-- If a descent step is taken whenever the current point is outside
the unit cell, some point among the first `3^n` is a closest residual. -/
theorem reaches_closest (hb : B.det ≠ 0) (p : ℕ → Vec K n)
    (h₀ : Cell B 2 (p 0))
    (hm : ∀ i < 3 ^ n, ¬ Cell B 1 (p i) → Move B (p i) (p (i + 1))) :
    ∃ i < 3 ^ n, Cell B 1 (p i) ∧
      ∃ z, p i = p 0 - point K B z ∧ ∀ w, normSq (p i) ≤ normSq (p 0 - point K B w) := by
  classical
  have he : ∃ i, Cell B 1 (p i) ∧ i < 3 ^ n := by
    by_contra h
    have hall : ∀ i < 3 ^ n, Move B (p i) (p (i + 1)) :=
      fun i hi => hm i hi (fun hc => h ⟨i, hc, hi⟩)
    exact (Nat.not_succ_le_self _) (walk_bound hb p h₀ hall)
  obtain ⟨hc, hi⟩ := Nat.find_spec he
  have hprev : ∀ j < Nat.find he, Move B (p j) (p (j + 1)) := by
    intro j hj
    exact hm j (hj.trans hi) fun h => (Nat.find_min he hj) ⟨h, hj.trans hi⟩
  exact ⟨_, hi, hc, closest_of_cell hc (walk_invariant hb p h₀ hprev).2⟩

end Walk
end DLog.VoronoiDescent
