import BinaryPT.Types

/-!
# Uniform polynomial bounds on natural numbers

All bounds in this file concern the *value* of a natural number. In
particular, an exponent in `Small.pow` is fixed across the input family.
-/

namespace BinaryPT.Small

variable {I : Type} {X : I → Tree} {f g : I → ℕ}

theorem const (X : I → Tree) (c : ℕ) : Small X (fun _ => c) :=
  ⟨c.size, fun _ =>
    (Nat.lt_size_self c).le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 _) _)⟩

theorem width (X : I → Tree) : Small X (fun i => (X i).width) :=
  ⟨1, fun i => by rw [pow_one]; exact Nat.le_add_right _ 2⟩

theorem mono (hf : Small X f) (h : ∀ i, g i ≤ f i) : Small X g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, fun i => (h i).trans (hk i)⟩

theorem congr (hf : Small X f) (h : ∀ i, f i = g i) : Small X g :=
  hf.mono fun i => (h i).ge

theorem max (hf : Small X f) (hg : Small X g) : Small X (fun i => max (f i) (g i)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨Max.max a b, fun i => max_le ?_ ?_⟩
  · exact (ha i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · exact (hb i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

theorem add (hf : Small X f) (hg : Small X g) : Small X (fun i => f i + g i) := by
  obtain ⟨k, hk⟩ := hf.max hg
  refine ⟨k+1, fun i => ?_⟩
  rw [pow_succ]
  have h := Nat.add_le_add ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))
  rw [← Nat.mul_two] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_left 2 _))

theorem mul (hf : Small X f) (hg : Small X g) : Small X (fun i => f i * g i) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a+b, fun i => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha i) (hb i)

theorem pow (hf : Small X f) (k : ℕ) : Small X (fun i => f i ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a*k, fun i => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha i) k

theorem cap (hf : Small X f) (k : ℕ) : Small X (fun i => (f i + 2)^k) :=
  (hf.add (const X 2)).pow k

/-- A varying exponent is allowed when there is a constant upper bound.
Adding one to the base also handles the case of `0 ^ 0`. -/
theorem pow_le (hf : Small X f) {k : ℕ} (h : ∀ i, g i ≤ k) :
    Small X (fun i => f i ^ g i) :=
  ((hf.add (const X 1)).pow k).mono fun i =>
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h i))

theorem succ (hf : Small X f) : Small X (fun i => (f i).succ) :=
  hf.add (const X 1)

theorem pred (hf : Small X f) : Small X (fun i => (f i).pred) :=
  hf.mono fun _ => Nat.pred_le _

theorem sub (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i - g i) :=
  hf.mono fun _ => Nat.sub_le _ _

theorem div (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i / g i) :=
  hf.mono fun _ => Nat.div_le_self _ _

theorem mod (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i % g i) :=
  hf.mono fun _ => Nat.mod_le _ _

/-- Bounding a remainder by the modulus requires a nonzero modulus. -/
theorem mod_right (hg : Small X g) (f : I → ℕ) (h : ∀ i, 0 < g i) :
    Small X (fun i => f i % g i) :=
  hg.mono fun i => (Nat.mod_lt _ (h i)).le

theorem min_left (hf : Small X f) (g : I → ℕ) : Small X (fun i => min (f i) (g i)) :=
  hf.mono fun _ => min_le_left _ _

theorem min_right (hg : Small X g) (f : I → ℕ) : Small X (fun i => min (f i) (g i)) :=
  hg.mono fun _ => min_le_right _ _

theorem gcd (hf : Small X f) (hg : Small X g) : Small X (fun i => (f i).gcd (g i)) := by
  apply (hf.max hg).mono
  intro i
  rcases Nat.eq_zero_or_pos (f i) with h | h
  · simp [h]
  · exact (Nat.gcd_le_left _ h).trans (le_max_left _ _)

theorem lcm (hf : Small X f) (hg : Small X g) : Small X (fun i => (f i).lcm (g i)) :=
  (hf.mul hg).div (fun i => (f i).gcd (g i))

theorem size (hf : Small X f) : Small X (fun i => (f i).size) :=
  hf.mono fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem sqrt (hf : Small X f) : Small X (fun i => (f i).sqrt) :=
  hf.mono fun _ => (Nat.le_mul_self _).trans (Nat.sqrt_le _)

theorem log2 (hf : Small X f) : Small X (fun i => (f i).log2) :=
  hf.mono fun _ => Nat.log2_le_self _

theorem log (hf : Small X f) (b : I → ℕ) : Small X (fun i => Nat.log (b i) (f i)) :=
  hf.mono fun _ => Nat.log_le_self _ _

theorem clog (hf : Small X f) (b : I → ℕ) : Small X (fun i => Nat.clog (b i) (f i)) := by
  apply hf.mono
  intro i
  rcases le_or_gt (b i) 1 with h | h
  · rw [Nat.clog_of_left_le_one h]
    exact Nat.zero_le _
  · exact Nat.clog_le_of_le_pow
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _))

/-- Rounding a small number down to a power of any base is small.
The separate zero case accounts for the value one when the exponent is zero. -/
theorem pow_log (hf : Small X f) (b : I → ℕ) :
    Small X (fun i => b i ^ Nat.log (b i) (f i)) := by
  apply hf.succ.mono
  intro i
  by_cases h : f i = 0
  · simp [h]
  · exact (Nat.pow_log_le_self _ h).trans (Nat.le_succ _)

/-- For rounding upwards, the base must also be small. -/
theorem pow_clog (hb : Small X g) (hf : Small X f) :
    Small X (fun i => g i ^ Nat.clog (g i) (f i)) := by
  apply (hb.mul hf).succ.mono
  intro i
  cases he : Nat.clog (g i) (f i) with
  | zero => rw [pow_zero]; exact Nat.succ_pos _
  | succ k =>
    rw [pow_succ']
    have hk : k < Nat.clog (g i) (f i) := he.symm ▸ Nat.lt_succ_self _
    exact (Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog hk).le).trans (Nat.le_succ _)

theorem two_pow_clog (hf : Small X f) : Small X (fun i => 2 ^ Nat.clog 2 (f i)) :=
  (const X 2).pow_clog hf

theorem two_pow_log2 (hf : Small X f) : Small X (fun i => 2 ^ (f i).log2) :=
  (hf.pow_log (fun _ => 2)).congr fun _ => by rw [Nat.log2_eq_log_two]

theorem two_pow_size (hf : Small X f) : Small X (fun i => 2 ^ (f i).size) := by
  apply ((const X 2).mul hf).succ.mono
  intro i
  cases he : (f i).size with
  | zero => rw [pow_zero]; exact Nat.succ_pos _
  | succ k =>
    rw [pow_succ']
    have hk : k < (f i).size := he.symm ▸ Nat.lt_succ_self _
    exact (Nat.mul_le_mul_left _ (Nat.lt_size.mp hk)).trans (Nat.le_succ _)

theorem pow_add {b : I → ℕ} (hf : Small X (fun i => b i ^ f i))
    (hg : Small X (fun i => b i ^ g i)) : Small X (fun i => b i ^ (f i + g i)) :=
  (hf.mul hg).congr fun _ => (Nat.pow_add _ _ _).symm

theorem pow_mul_const {b : I → ℕ} (hf : Small X (fun i => b i ^ f i)) (k : ℕ) :
    Small X (fun i => b i ^ (f i * k)) :=
  (hf.pow k).congr fun _ => (pow_mul _ _ _).symm

theorem pow_const_mul {b : I → ℕ} (hf : Small X (fun i => b i ^ f i)) (k : ℕ) :
    Small X (fun i => b i ^ (k * f i)) :=
  (hf.pow_mul_const k).congr fun _ => by rw [Nat.mul_comm]

theorem shiftRight (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i >>> g i) :=
  hf.mono fun _ => Nat.shiftRight_le _ _

theorem shiftLeft (hf : Small X f) (k : ℕ) : Small X (fun i => f i <<< k) :=
  (hf.mul (const X (2 ^ k))).congr fun _ => (Nat.shiftLeft_eq_mul_pow _ _).symm

theorem bool (X : I → Tree) (b : I → Bool) : Small X (fun i => (b i).toNat) :=
  (const X 1).mono fun _ => Bool.toNat_le _

theorem ite (hf : Small X f) (hg : Small X g) (p : I → Prop) [∀ i, Decidable (p i)] :
    Small X (fun i => if p i then f i else g i) := by
  apply (hf.max hg).mono
  intro i
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A uniform bound on each summand and a bound on the number of summands
suffice even if the index type and the finite set depend on the input. -/
theorem sum {A : I → Type*} {s : ∀ i, Finset (A i)} {v : ∀ i, A i → ℕ}
    (hs : Small X (fun i => (s i).card)) (hf : Small X f)
    (h : ∀ i, ∀ j ∈ s i, v i j ≤ f i) :
    Small X (fun i => ∑ j ∈ s i, v i j) := by
  apply (hs.mul hf).mono
  intro i
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (s i) (v i) (f i) (h i)

theorem sum_range {v : I → ℕ → ℕ} (hf : Small X f) (hg : Small X g)
    (h : ∀ i, ∀ j < f i, v i j ≤ g i) :
    Small X (fun i => ∑ j ∈ Finset.range (f i), v i j) :=
  sum (s := fun i => Finset.range (f i)) (v := v)
    (hf.congr fun _ => (Finset.card_range _).symm) hg
    fun i j hj => h i j (Finset.mem_range.mp hj)

theorem list_sum {v : I → List ℕ} (hv : Small X (fun i => (v i).length)) (hf : Small X f)
    (h : ∀ i, ∀ j ∈ v i, j ≤ f i) : Small X (fun i => (v i).sum) := by
  apply (hv.mul hf).mono
  intro i
  simpa only [smul_eq_mul] using List.sum_le_card_nsmul (v i) (f i) (h i)

end BinaryPT.Small
