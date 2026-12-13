import Mathlib

/-!
# Bounds for enumeration after the partial Poisson transformation

The geometric input is `SegmentBound`. For `StableBlock` the additional hypothesis
is a volume lower bound on every prefix. The tree estimates use only the radius
restriction on children of reachable nodes. Lists and runs may be empty.
-/

namespace DLog.Enumeration

/-- A nonempty suffix starts at or above the cutoff. -/
def StartsAt (τ : ℝ) : List ℝ → Prop
  | [] => True
  | a :: _ => τ ≤ a

/-- The unit cutoff used in the normalized block argument. -/
abbrev FirstLarge := StartsAt 1

/-- Minkowski's inequality for every nonempty contiguous block of lengths.
The block consists of its first entry `a` and the following list `b`. -/
def SegmentBound (s : List ℝ) : Prop :=
  ∀ (left : List ℝ) (a : ℝ) (b right : List ℝ), s = left ++ a :: (b ++ right) →
    a ^ (b.length + 1) ≤ ((b.length : ℝ) + 1) ^ (((b.length : ℝ) + 1) / 2) * (a * b.prod)

/-- The cost contributed by short orthogonal lengths. -/
noncomputable def penalty (s : List ℝ) : ℝ := (s.map fun x => max 1 x⁻¹).prod

theorem penalty_append (s t : List ℝ) : penalty (s ++ t) = penalty s * penalty t := by
  simp [penalty]

theorem penalty_ge_one (s : List ℝ) : 1 ≤ penalty s := by
  apply List.one_le_prod
  simp

theorem SegmentBound.suffix {l s : List ℝ} (h : SegmentBound (l ++ s)) : SegmentBound s := by
  intro left a b right hs
  exact h (l ++ left) a b right (by simp only [hs, List.append_assoc])

private theorem sqrt_pow_eq (d : ℕ) :
    Real.sqrt d ^ d = (d : ℝ) ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
  congr 1
  ring

/-- Split at the longest prefix of lengths strictly below the cutoff. -/
theorem split_at_cutoff (τ : ℝ) (s : List ℝ) :
    ∃ b t : List ℝ, s = b ++ t ∧ (∀ x ∈ b, x < τ) ∧ StartsAt τ t := by
  induction s with
  | nil => exact ⟨[], [], rfl, by simp, trivial⟩
  | cons x s ih =>
    by_cases hx : x < τ
    · obtain ⟨b, t, rfl, hb, ht⟩ := ih
      exact ⟨x :: b, t, rfl, by simpa [hx] using hb, ht⟩
    · exact ⟨[], x :: s, rfl, by simp, le_of_not_gt hx⟩

private theorem block_bound {a : ℝ} {b : List ℝ} {D : ℕ}
    (ha : 1 ≤ a) (hp : ∀ x ∈ b, 0 < x) (hb : ∀ x ∈ b, x < 1)
    (hd : b.length + 1 ≤ D)
    (hm : a ^ (b.length + 1) ≤ ((b.length : ℝ) + 1) ^ (((b.length : ℝ) + 1) / 2) *
      (a * b.prod)) :
    penalty (a :: b) ≤ Real.sqrt D ^ (b.length + 1) := by
  have he : penalty (a :: b) = b.prod⁻¹ := by
    rw [penalty, List.map_cons, List.prod_cons, max_eq_left (inv_le_one_of_one_le₀ ha),
      one_mul, List.prod_inv]
    exact congrArg List.prod (List.map_congr_left fun x hx =>
      max_eq_right ((one_le_inv₀ (hp x hx)).2 (hb x hx).le))
  rw [he]
  apply le_trans _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr hd)) (b.length + 1))
  rw [inv_le_iff_one_le_mul₀ (List.prod_pos hp), sqrt_pow_eq, Nat.cast_add, Nat.cast_one]
  apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le zero_lt_one ha)).mp
  calc
    a * 1 ≤ a * a ^ b.length := mul_le_mul_of_nonneg_left (one_le_pow₀ ha)
      (zero_le_one.trans ha)
    _ = a ^ (b.length + 1) := (pow_succ' _ _).symm
    _ ≤ _ := hm.trans_eq (by ring)

/-- Each induction step consumes a large entry and exactly the short run after it. -/
theorem penalty_le_sqrt_pow {s : List ℝ} {D : ℕ}
    (hp : ∀ x ∈ s, 0 < x) (hf : FirstLarge s) (hm : SegmentBound s) (hd : s.length ≤ D) :
    penalty s ≤ Real.sqrt D ^ s.length := by
  induction s using WellFounded.induction (measure List.length).wf with
  | h s ih =>
    cases s with
    | nil => simp [penalty]
    | cons a xs =>
      obtain ⟨b, t, rfl, hb, ht⟩ := split_at_cutoff 1 xs
      simp only [List.length_cons, List.length_append] at hd
      have h₁ : penalty (a :: b) ≤ Real.sqrt D ^ (b.length + 1) :=
        block_bound hf (fun x hx => hp x (by simp [hx])) hb (by omega) (hm [] a b t rfl)
      have h₂ : penalty t ≤ Real.sqrt D ^ t.length :=
        ih t (by change t.length < (a :: (b ++ t)).length; simp)
          (fun x hx => hp x (by simp [hx])) ht (SegmentBound.suffix (l := a :: b) hm)
          (by omega)
      change penalty ((a :: b) ++ t) ≤ Real.sqrt D ^ ((a :: b) ++ t).length
      rw [penalty_append, List.length_append, List.length_cons, pow_add]
      exact mul_le_mul h₁ h₂ (zero_le_one.trans (penalty_ge_one t)) (by positivity)

/-- The original half-exponent bound, with any ambient dimension including zero. -/
theorem penalty_le {s : List ℝ} {D : ℕ}
    (hp : ∀ x ∈ s, 0 < x) (hf : FirstLarge s) (hm : SegmentBound s) (hd : s.length ≤ D) :
    penalty s ≤ (D : ℝ) ^ ((D : ℝ) / 2) := by
  rw [← sqrt_pow_eq]
  apply (penalty_le_sqrt_pow hp hf hm hd).trans
  by_cases hD : D = 0
  · rw [show s.length = D by omega]
  · exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD)) hd

/-- Positive lengths below the chosen cutoff are reversed and replaced by reciprocals. -/
noncomputable def dual (p : List ℝ) : List ℝ := p.reverse.map fun x => x⁻¹

/-- The product bounding the number of choices, with parameter `2 * R` for radius `R`. -/
noncomputable def factors (θ : ℝ) (s : List ℝ) : ℝ :=
  (s.map fun x => 1 + θ / x).prod

theorem factors_append (θ : ℝ) (s t : List ℝ) :
    factors θ (s ++ t) = factors θ s * factors θ t := by
  simp [factors]

theorem factors_ge_one {θ : ℝ} {s : List ℝ} (hθ : 0 ≤ θ) (hp : ∀ x ∈ s, 0 < x) :
    1 ≤ factors θ s := by
  apply List.one_le_prod
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact le_add_of_nonneg_right (div_nonneg hθ (hp x hx).le)

theorem dual_pos {p : List ℝ} (hp : ∀ x ∈ p, 0 < x) : ∀ y ∈ dual p, 0 < y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact inv_pos.mpr (hp x (List.mem_reverse.mp hx))

theorem penalty_append_large {t : List ℝ} (s : List ℝ) (ht : ∀ x ∈ t, 1 ≤ x) :
    penalty (s ++ t) = penalty s := by
  have he : penalty t = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact max_eq_left (inv_le_one_of_one_le₀ (ht x hx))
  rw [penalty_append, he, mul_one]

theorem penalty_append_dual {p : List ℝ} (s : List ℝ) (hp : ∀ x ∈ p, 0 < x ∧ x ≤ 1) :
    penalty (s ++ dual p) = penalty s := by
  apply penalty_append_large
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨h₁, h₂⟩ := hp x (List.mem_reverse.mp hx)
  exact (one_le_inv₀ h₁).mpr h₂

/-- Separate the uniform cost from the contribution of lengths shorter than `τ`. -/
theorem factors_scaled_le {θ τ : ℝ} {s : List ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ)
    (hs : ∀ x ∈ s, 0 < x) :
    factors θ s ≤ (1 + θ / τ) ^ s.length * (s.map fun x => max 1 (τ / x)).prod := by
  calc
    factors θ s ≤ (s.map fun x => (1 + θ / τ) * max 1 (τ / x)).prod := by
      apply List.prod_map_le_prod_map₀
      · intro x hx
        have := hs x hx
        positivity
      · intro x hx
        have hx' := hs x hx
        rw [add_mul, one_mul, show θ / x = θ / τ * (τ / x) by field_simp]
        exact add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    _ = _ := by rw [List.prod_map_mul, List.map_const', List.prod_replicate]

theorem factors_le {θ : ℝ} {s : List ℝ} (hθ : 0 ≤ θ) (hs : ∀ x ∈ s, 0 < x) :
    factors θ s ≤ (1 + θ) ^ s.length * penalty s := by
  simpa [penalty, one_div] using factors_scaled_le hθ zero_lt_one hs

/-- Unit cutoff, with an arbitrary appended list of lengths at least one. -/
theorem factors_append_large_le {θ : ℝ} {s t : List ℝ} {D : ℕ}
    (hθ : 0 ≤ θ) (hs : ∀ x ∈ s, 0 < x) (hf : FirstLarge s) (hm : SegmentBound s)
    (ht : ∀ x ∈ t, 1 ≤ x) (hd : s.length + t.length = D) :
    factors θ (s ++ t) ≤ (1 + θ) ^ D * (D : ℝ) ^ ((D : ℝ) / 2) := by
  have hh : ∀ x ∈ s ++ t, 0 < x := by
    intro x hx
    exact (List.mem_append.mp hx).elim (hs x) (fun h => zero_lt_one.trans_le (ht x h))
  apply (factors_le hθ hh).trans
  rw [List.length_append, hd, penalty_append_large s ht]
  exact mul_le_mul_of_nonneg_left (penalty_le hs hf hm (by omega)) (by positivity)

/-- Uniform scaling preserves the contiguous block hypothesis. -/
theorem SegmentBound.normalize {s : List ℝ} {τ : ℝ} (hm : SegmentBound s) (hτ : 0 < τ) :
    SegmentBound (s.map fun x => x / τ) := by
  intro left a b right he
  obtain ⟨l, t, rfl, rfl, ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨x, u, rfl, rfl, hu⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨m, r, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hu
  have hprod : (m.map fun y => y / τ).prod = m.prod / τ ^ m.length := by
    clear hm hu ht he
    induction m with
    | nil => simp
    | cons y m ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ', List.prod_cons,
        div_mul_div_comm]
  rw [List.length_map, hprod, div_pow, div_mul_div_comm, ← pow_succ', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hm l x m r rfl) (by positivity)

theorem normalized_penalty_le {τ : ℝ} {s : List ℝ} {D : ℕ}
    (hτ : 0 < τ) (hs : ∀ x ∈ s, 0 < x) (hf : StartsAt τ s) (hm : SegmentBound s)
    (hd : s.length ≤ D) :
    (s.map fun x => max 1 (τ / x)).prod ≤ Real.sqrt D ^ s.length := by
  have hpos : ∀ y ∈ s.map (fun x => x / τ), 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact div_pos (hs x hx) hτ
  have hfirst : FirstLarge (s.map fun x => x / τ) := by
    cases s with
    | nil => trivial
    | cons x xs => exact (one_le_div hτ).mpr hf
  simpa [penalty, List.map_map, Function.comp_def, inv_div] using
    penalty_le_sqrt_pow hpos hfirst (hm.normalize hτ) (D := D) (by simpa using hd)

/-- The queue of lengths is in traversal order. `z` holds the already fixed coefficients.
A visit includes the current node, even when it has no children. -/
def visits (choices : List ℤ → Finset ℤ) : List ℝ → List ℤ → ℕ
  | [], _ => 1
  | _ :: t, z => 1 + ∑ i ∈ choices z, visits choices t (i :: z)

/-! ## Blocks whose prefix volumes are at least one -/

/-- All geometric hypotheses for one block of orthogonal lengths. -/
structure StableBlock (r : List ℝ) : Prop where
  pos : ∀ x ∈ r, 0 < x
  segment : SegmentBound r
  volume : ∀ p : List ℝ, p <+: r → 1 ≤ p.prod

/-- The initial prefix contains only lengths below the cutoff, and has volume at least one. -/
private theorem short_prefix_le {θ : ℝ} {p : List ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ x ∈ p, 0 < x) (hsmall : ∀ x ∈ p, x < θ) (hvol : 1 ≤ p.prod) :
    (p.map fun x => max 1 (θ / x)).prod ≤ θ ^ p.length := by
  have he : (p.map fun x => max 1 (θ / x)) = (p.map fun x => θ * x⁻¹) := by
    apply List.map_congr_left
    intro x hx
    rw [max_eq_right ((one_le_div (hp x hx)).mpr (hsmall x hx).le), div_eq_mul_inv]
  rw [he, List.prod_map_mul, List.map_const', List.prod_replicate, ← List.prod_inv,
    ← div_eq_mul_inv]
  exact div_le_self (pow_nonneg hθ _) hvol

private theorem scaled_penalty_nonneg (θ : ℝ) (r : List ℝ) :
    0 ≤ (r.map fun x => max 1 (θ / x)).prod := by
  apply zero_le_one.trans
  apply List.one_le_prod
  simp

/-- Combine the initial prefix volume bound with the normalized suffix inequality. -/
theorem stable_penalty_le {θ : ℝ} {r : List ℝ} {D : ℕ}
    (hθ : 1 ≤ θ) (hD : (D : ℝ) ≤ θ ^ 2) (hr : StableBlock r) (hd : r.length ≤ D) :
    (r.map fun x => max 1 (θ / x)).prod ≤ θ ^ r.length := by
  obtain ⟨p, s, rfl, hsmall, hf⟩ := split_at_cutoff θ r
  have ht := zero_lt_one.trans_le hθ
  have hp : ∀ x ∈ p, 0 < x := fun x hx => hr.pos x (List.mem_append_left _ hx)
  have hs : ∀ x ∈ s, 0 < x := fun x hx => hr.pos x (List.mem_append_right _ hx)
  have h₁ := short_prefix_le ht.le hp hsmall (hr.volume p (List.prefix_append p s))
  have h₂ := normalized_penalty_le ht hs hf hr.segment.suffix (D := D)
    (by rw [List.length_append] at hd; omega)
  have hc : Real.sqrt D ≤ θ := Real.sqrt_le_iff.mpr ⟨ht.le, hD⟩
  rw [List.map_append, List.prod_append, List.length_append, pow_add]
  exact mul_le_mul h₁ (h₂.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hc _))
    (scaled_penalty_nonneg _ _) (by positivity)

private theorem factors_of_scaled_penalty {θ : ℝ} {r : List ℝ} (hθ : 1 ≤ θ)
    (hp : ∀ x ∈ r, 0 < x) (hb : (r.map fun x => max 1 (θ / x)).prod ≤ θ ^ r.length) :
    factors θ r ≤ (2 * θ) ^ r.length := by
  have ht := zero_lt_one.trans_le hθ
  apply (factors_scaled_le ht.le ht hp).trans
  rw [div_self ht.ne', one_add_one_eq_two, mul_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem stable_factors_le {θ : ℝ} {r : List ℝ} {D : ℕ}
    (hθ : 1 ≤ θ) (hD : (D : ℝ) ≤ θ ^ 2) (hr : StableBlock r) (hd : r.length ≤ D) :
    factors θ r ≤ (2 * θ) ^ r.length :=
  factors_of_scaled_penalty hθ hr.pos (stable_penalty_le hθ hD hr hd)

/-- No contiguous block inequality is needed across boundaries of different blocks. -/
theorem stable_blocks_penalty_le {θ : ℝ} {blocks : List (List ℝ)} {D : ℕ}
    (hθ : 1 ≤ θ) (hD : (D : ℝ) ≤ θ ^ 2)
    (hb : ∀ r ∈ blocks, StableBlock r ∧ r.length ≤ D) :
    (blocks.flatten.map fun x => max 1 (θ / x)).prod ≤ θ ^ blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons r blocks ih =>
    obtain ⟨hr, hd⟩ := hb r (by simp)
    have ht := ih (fun b h => hb b (by simp [h]))
    rw [List.flatten_cons, List.map_append, List.prod_append, List.length_append, pow_add]
    have hpos := zero_lt_one.trans_le hθ
    exact mul_le_mul (stable_penalty_le hθ hD hr hd) ht
      (scaled_penalty_nonneg _ _) (by positivity)

private theorem stable_blocks_pos {blocks : List (List ℝ)} {D : ℕ}
    (hb : ∀ r ∈ blocks, StableBlock r ∧ r.length ≤ D) :
    ∀ x ∈ blocks.flatten, 0 < x := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
  exact (hb r hr).1.pos x hxr

theorem stable_blocks_factors_le {θ : ℝ} {blocks : List (List ℝ)} {D : ℕ}
    (hθ : 1 ≤ θ) (hD : (D : ℝ) ≤ θ ^ 2)
    (hb : ∀ r ∈ blocks, StableBlock r ∧ r.length ≤ D) :
    factors θ blocks.flatten ≤ (2 * θ) ^ blocks.flatten.length := by
  exact factors_of_scaled_penalty hθ (stable_blocks_pos hb) (stable_blocks_penalty_le hθ hD hb)

/-! ## Alternating reduction at the earliest minimum prefix volume -/

theorem dual_append (p s : List ℝ) : dual (p ++ s) = dual s ++ dual p := by
  simp [dual]

theorem dual_dual (p : List ℝ) : dual (dual p) = p := by
  simp [dual, ← List.map_reverse]

theorem dual_prod (p : List ℝ) : (dual p).prod = p.prod⁻¹ := by
  rw [dual, ← List.prod_inv, List.prod_reverse]

/-- Minimize the prefix product, breaking ties by the smallest prefix length. -/
structure Earliest (r p : List ℝ) : Prop where
  isPrefix : p <+: r
  minimal : ∀ q : List ℝ, q <+: r → p.prod ≤ q.prod
  strict : ∀ q : List ℝ, q <+: r → q.length < p.length → p.prod < q.prod

theorem earliest_exists (r : List ℝ) : ∃ p : List ℝ, Earliest r p := by
  let A := r.inits.toFinset
  have mem (q : List ℝ) : q ∈ A ↔ q <+: r := by simp only [A, List.mem_toFinset, List.mem_inits]
  obtain ⟨u, hu, hmin⟩ := A.exists_min_image List.prod ⟨[], (mem []).mpr List.nil_prefix⟩
  let B := A.filter fun q => q.prod = u.prod
  obtain ⟨p, hp, hlen⟩ := B.exists_min_image List.length ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hpA, he⟩ := Finset.mem_filter.mp hp
  have hle (q : List ℝ) (hq : q <+: r) : p.prod ≤ q.prod :=
    he.trans_le (hmin q ((mem q).mpr hq))
  refine ⟨p, (mem p).mp hpA, hle, ?_⟩
  intro q hq hlt
  apply lt_of_le_of_ne (hle q hq)
  intro heq
  exact hlt.not_ge (hlen q (Finset.mem_filter.mpr ⟨(mem q).mpr hq, heq.symm.trans he⟩))

theorem Earliest.unique {r p q : List ℝ} (hp : Earliest r p) (hq : Earliest r q) : p = q := by
  have hl : p.length = q.length := le_antisymm
    (le_of_not_gt fun h => (hp.strict q hq.isPrefix h).not_ge (hq.minimal p hp.isPrefix))
    (le_of_not_gt fun h => (hq.strict p hp.isPrefix h).not_ge (hp.minimal q hq.isPrefix))
  exact (List.prefix_iff_eq_take.mp hp.isPrefix).trans
    ((congrArg (fun n => r.take n) hl).trans (List.prefix_iff_eq_take.mp hq.isPrefix).symm)

theorem Earliest.stable {p s : List ℝ} (he : Earliest (p ++ s) p)
    (hp : ∀ x ∈ p ++ s, 0 < x) (hm : SegmentBound (p ++ s)) : StableBlock s := by
  refine ⟨fun x hx => hp x (List.mem_append_right _ hx), hm.suffix, ?_⟩
  intro q hq
  have hpre : p ++ q <+: p ++ s := by
    obtain ⟨t, rfl⟩ := hq
    exact ⟨t, List.append_assoc ..⟩
  have hpos : 0 < p.prod := List.prod_pos (fun x hx => hp x (List.mem_append_left _ hx))
  apply (mul_le_mul_iff_right₀ hpos).mp
  simpa only [mul_one, List.prod_append] using he.minimal _ hpre

theorem Earliest.prod_lt_one {r p : List ℝ} (he : Earliest r p) (hp : p ≠ []) :
    p.prod < 1 :=
  he.strict [] List.nil_prefix (List.length_pos_of_ne_nil hp)

theorem Earliest.dual_gt_one {r p : List ℝ} (he : Earliest r p)
    (hr : ∀ x ∈ r, 0 < x) (hp : p ≠ []) : 1 < (dual p).prod := by
  rw [dual_prod, one_lt_inv_iff₀]
  exact ⟨List.prod_pos (fun x hx => hr x (he.isPrefix.subset hx)), he.prod_lt_one hp⟩

/-- After the first nontrivial inversion the next reduction loses at least one rank. -/
theorem Earliest.rank_drop {r p : List ℝ} (he : Earliest r p) (hr : r ≠ [])
    (hvol : 1 ≤ r.prod) : p.length < r.length := by
  by_contra! h
  have hpr := he.isPrefix.eq_of_length_le h
  subst p
  exact (he.prod_lt_one hr).not_ge hvol

/-- The extra step is needed only if the initial volume is strictly below one. -/
noncomputable def budget (r : List ℝ) : ℕ := r.length + if r.prod < 1 then 1 else 0

theorem Earliest.decrease {r p : List ℝ} (he : Earliest r p) (hr : r ≠ [])
    (hpos : ∀ x ∈ r, 0 < x) : budget (dual p) < budget r := by
  have hv : 1 ≤ (dual p).prod := by
    by_cases h : p = []
    · simp [h, dual]
    · exact (he.dual_gt_one hpos h).le
  have hl : (dual p).length = p.length := by simp [dual]
  rw [budget, if_neg hv.not_gt, Nat.add_zero, hl, budget]
  split
  · exact Nat.lt_succ_of_le he.isPrefix.length_le
  · rename_i h
    exact he.rank_drop hr (le_of_not_gt h)

/-- The state may carry the full lattice and its basis. Its reduced lengths are
fixed by that state. The only required geometric facts are positivity, preservation
of rank and volume, the block inequalities, and the lengths of a reversed dual
prefix. No stability or termination condition is imposed on the reduction. -/
structure Reduction (A : Type*) where
  input : A → List ℝ
  hkz : A → List ℝ
  next : A → ℕ → A
  pos : ∀ a x, x ∈ hkz a → 0 < x
  rank : ∀ a, (hkz a).length = (input a).length
  volume : ∀ a, (hkz a).prod = (input a).prod
  segment : ∀ a, SegmentBound (hkz a)
  next_input : ∀ a p, p <+: hkz a → input (next a p.length) = dual p

variable {A : Type*} {G : Reduction A} {a : A} {n : ℕ} {u v : List ℝ}

/-- A complete trace with `n` reduction calls and final basis lengths `u ++ v`.
The recursive problem is dual to the minimum prefix. When returning to the current
orientation its two output lists trade places and take reversed reciprocals. -/
inductive Run (G : Reduction A) : A → ℕ → List ℝ → List ℝ → Prop
  | done {a : A} (hz : G.input a = []) : Run G a 0 [] []
  | step {a : A} {p s : List ℝ} {n : ℕ} {q t : List ℝ}
      (hz : G.input a ≠ []) (hs : G.hkz a = p ++ s)
      (he : Earliest (G.hkz a) p) (child : Run G (G.next a p.length) n q t) :
      Run G a (n + 1) (dual t) (dual q ++ s)

theorem Reduction.decrease (G : Reduction A) {a : A} {p : List ℝ} (hz : G.input a ≠ [])
    (he : Earliest (G.hkz a) p) : budget (G.input (G.next a p.length)) < budget (G.input a) := by
  have hn : G.hkz a ≠ [] := List.length_pos_iff.mp <| by
    rw [G.rank]
    exact List.length_pos_of_ne_nil hz
  have hb : budget (G.hkz a) = budget (G.input a) := by
    rw [budget, budget, G.rank, G.volume]
  rw [G.next_input a p he.isPrefix, ← hb]
  exact he.decrease hn (G.pos a)

/-- Every fixed reduction procedure satisfying the geometric interface terminates. -/
theorem run_exists (G : Reduction A) (a : A) : ∃ n u v, Run G a n u v := by
  induction a using WellFounded.induction (measure (fun x => budget (G.input x))).wf with
  | h a ih =>
    by_cases hz : G.input a = []
    · exact ⟨0, [], [], .done hz⟩
    obtain ⟨p, he⟩ := earliest_exists (G.hkz a)
    obtain ⟨s, hs⟩ := he.isPrefix
    obtain ⟨n, q, t, hchild⟩ := ih (G.next a p.length) (G.decrease hz he)
    exact ⟨n + 1, dual t, dual q ++ s, .step hz hs.symm he hchild⟩

/-- Tie breaking makes the output and number of calls deterministic for a fixed reduction. -/
theorem Run.unique {k : ℕ} {x y : List ℝ} (h : Run G a n u v) (g : Run G a k x y) :
    n = k ∧ u = x ∧ v = y := by
  induction h generalizing k x y with
  | done hz =>
    cases g with
    | done => exact ⟨rfl, rfl, rfl⟩
    | step hn => exact (hn hz).elim
  | step hn hs he _ ih =>
    cases g with
    | done hz => exact (hn hz).elim
    | step _ hs' he' child =>
      obtain rfl := he.unique he'
      obtain rfl := List.append_cancel_left (hs.symm.trans hs')
      obtain ⟨rfl, rfl, rfl⟩ := ih child
      exact ⟨rfl, rfl, rfl⟩

theorem Run.steps (h : Run G a n u v) : n ≤ budget (G.input a) := by
  induction h with
  | done => exact Nat.zero_le _
  | step hz _ he _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (G.decrease hz he))

theorem Run.steps_le (h : Run G a n u v) : n ≤ (G.input a).length + 1 := by
  apply h.steps.trans
  unfold budget
  split <;> omega

theorem Run.steps_le_of_volume (h : Run G a n u v) (hv : 1 ≤ (G.input a).prod) :
    n ≤ (G.input a).length := by
  simpa only [budget, if_neg hv.not_gt, Nat.add_zero] using h.steps

theorem Run.rank_volume (h : Run G a n u v) :
    (u ++ v).length = (G.input a).length ∧ (u ++ v).prod = (G.input a).prod := by
  induction h with
  | done hz => simp [hz]
  | @step a p s n q t _ hs he _ ih =>
    rw [G.next_input a p he.isPrefix] at ih
    rw [← G.rank a, ← G.volume a, hs, ← List.append_assoc, ← dual_append]
    constructor
    · simpa only [dual, List.length_map, List.length_reverse, List.length_append] using
        congrArg (· + s.length) ih.1
    · rw [List.prod_append, dual_prod, ih.2, dual_prod, inv_inv, List.prod_append]

/-- An optional geometric invariant propagates through the trace if bases of the
dual prefix can be lifted back to the original prefix without changing the suffix. -/
theorem Run.lift {P : A → List ℝ → Prop} (h : Run G a n u v)
    (empty : ∀ x, G.input x = [] → P x [])
    (lift : ∀ x p s w, G.hkz x = p ++ s → P (G.next x p.length) w → P x (dual w ++ s)) :
    P a (u ++ v) := by
  induction h with
  | done hz => exact empty _ hz
  | step _ hs _ _ ih =>
    rw [← List.append_assoc, ← dual_append]
    exact lift _ _ _ _ hs ih

/-- A nonempty minimum prefix has volume below one, so the next prefix is strictly
shorter, even if this round kept no suffix. -/
theorem Reduction.next_rank_drop (G : Reduction A) {a : A} {p q : List ℝ}
    (he : Earliest (G.hkz a) p) (hp : p ≠ [])
    (hq : Earliest (G.hkz (G.next a p.length)) q) : q.length < p.length := by
  have hl : (G.hkz (G.next a p.length)).length = p.length := by
    rw [G.rank, G.next_input a p he.isPrefix]
    simp [dual]
  have hv : 1 < (G.hkz (G.next a p.length)).prod := by
    rw [G.volume, G.next_input a p he.isPrefix]
    exact he.dual_gt_one (G.pos a) hp
  have hn : G.hkz (G.next a p.length) ≠ [] :=
    List.length_pos_iff.mp (hl.symm ▸ List.length_pos_of_ne_nil hp)
  exact (hq.rank_drop hn hv.le).trans_eq hl

/-- A concatenation of nonempty stable blocks. The list of blocks may be empty. -/
def StableChain (r : List ℝ) : Prop :=
  ∃ blocks : List (List ℝ), blocks.flatten = r ∧ ∀ b ∈ blocks, b ≠ [] ∧ StableBlock b

theorem stable_nil : StableChain [] := ⟨[], rfl, by simp⟩

theorem StableBlock.chain {b : List ℝ} (h : StableBlock b) : StableChain b := by
  by_cases hb : b = []
  · exact hb.symm ▸ stable_nil
  · exact ⟨[b], by simp, by simpa using And.intro hb h⟩

theorem StableChain.append (hu : StableChain u) (hv : StableChain v) : StableChain (u ++ v) := by
  obtain ⟨bs, rfl, hb⟩ := hu
  obtain ⟨cs, rfl, hc⟩ := hv
  exact ⟨bs ++ cs, List.flatten_append, fun b h => (List.mem_append.mp h).elim (hb b) (hc b)⟩

theorem Run.stable (h : Run G a n u v) : StableChain v ∧ StableChain (dual u) := by
  induction h with
  | done => exact ⟨stable_nil, stable_nil⟩
  | @step a p s n q t _ hs he _ ih =>
    have hpos := G.pos a
    have hm := G.segment a
    rw [hs] at hpos hm he
    rw [dual_dual]
    exact ⟨ih.2.append (he.stable hpos hm).chain, ih.1⟩

/-- The original basis is split into `u ++ v`. For enumeration the two lists are
`v` and `dual u`, each a concatenation of stable blocks. -/
theorem stable_partition (G : Reduction A) (a : A) :
    ∃ n u v, Run G a n u v ∧ n ≤ (G.input a).length + 1 ∧
      (u ++ v).length = (G.input a).length ∧ (u ++ v).prod = (G.input a).prod ∧
      StableChain v ∧ StableChain (dual u) := by
  obtain ⟨n, u, v, h⟩ := run_exists G a
  exact ⟨n, u, v, h, h.steps_le, h.rank_volume.1, h.rank_volume.2, h.stable⟩

/-- Pass directly from a reduction trace to the product estimate on the two lists. -/
theorem Run.factors_le {θ : ℝ} {D : ℕ} (h : Run G a n u v)
    (hd : (G.input a).length = D) (hθ : 1 ≤ θ) (hD : (D : ℝ) ≤ θ ^ 2) :
    factors θ (v ++ dual u) ≤ (2 * θ) ^ D := by
  have hl : (v ++ dual u).length = D := by
    rw [← hd, ← h.rank_volume.1]
    simp [dual, add_comm]
  obtain ⟨blocks, hb, hs⟩ := h.stable.1.append h.stable.2
  rw [← hb] at hl ⊢
  have hbound (r) (hr : r ∈ blocks) : StableBlock r ∧ r.length ≤ D :=
    ⟨(hs r hr).2, (List.sublist_flatten_of_mem hr).length_le.trans_eq hl⟩
  simpa only [hl] using stable_blocks_factors_le hθ hD hbound

/-! ## Gaussian weighting of the enumeration tree -/

open Real

noncomputable section

/-- Gaussian value as a function of squared distance. For the tree estimate the
argument may be negative because the total allowance has been subtracted. -/
def weight (θ E : ℝ) : ℝ := exp (-π * E / θ ^ 2)

def sample (w c : ℝ) (i : ℤ) : ℝ := weight w (((i : ℝ) - c) ^ 2)

/-- Supplied by `DLog.Gaussian.G_summable` and `DLog.Gaussian.G_mass`. -/
def GaussianMass : Prop :=
  ∀ {w : ℝ}, 0 < w → ∀ c : ℝ, Summable (sample w c) ∧ (∑' i, sample w c i) ≤ 1 + w

private theorem weight_step {θ h : ℝ} (i : ℤ) (c E : ℝ) :
    weight θ ((h * ((i : ℝ) - c)) ^ 2 + E) = sample (θ / h) c i * weight θ E := by
  rw [sample, weight, weight, weight, ← exp_add, div_pow, div_div_eq_mul_div]
  congr 1
  ring

/-- The excess `E` is the squared norm already spent minus the squared radius.
Each unvisited coordinate has its own length and each reachable node its own center. -/
def InBall (choices : List ℤ → Finset ℤ) : List ℝ → List ℤ → ℝ → Prop
  | [], _, E => E ≤ 0
  | h :: t, z, E => E ≤ 0 ∧ ∃ c : ℝ, ∀ i ∈ choices z,
      InBall choices t (i :: z) ((h * ((i : ℝ) - c)) ^ 2 + E)

private theorem weight_ge_one {E : ℝ} (hE : E ≤ 0) (θ : ℝ) : 1 ≤ weight θ E := by
  rw [weight, one_le_exp_iff]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pi_pos.le) hE)
    (sq_nonneg _)

/-- Sum one Gaussian factor over the feasible children at each node. The leading
factor accounts for all depths from the root through the last level. -/
theorem weighted_visits_le (gm : GaussianMass) {choices : List ℤ → Finset ℤ}
    {s : List ℝ} {z : List ℤ} {θ E : ℝ} (hθ : 0 < θ) (hs : ∀ x ∈ s, 0 < x)
    (hw : InBall choices s z E) :
    (visits choices s z : ℝ) ≤ ((s.length : ℝ) + 1) * weight θ E * factors θ s := by
  induction s generalizing z E with
  | nil =>
    have he : E ≤ 0 := hw
    simpa [visits, factors] using weight_ge_one he θ
  | cons h t ih =>
    obtain ⟨he, c, hc⟩ := hw
    have hh := hs h (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (by simp [hx])
    have h₁ := weight_ge_one he θ
    have h₂ := factors_ge_one hθ.le ht
    let M := ((t.length : ℝ) + 1) * weight θ E * factors θ t
    have hm : 0 ≤ M := mul_nonneg
      (mul_nonneg (by positivity) (zero_le_one.trans h₁)) (zero_le_one.trans h₂)
    obtain ⟨hsm, hmass⟩ := gm (div_pos hθ hh) c
    have hsum : ∑ i ∈ choices z, sample (θ / h) c i ≤ 1 + θ / h :=
      (hsm.sum_le_tsum _ (fun _ _ => (exp_pos _).le)).trans hmass
    have hchildren : ∑ i ∈ choices z, (visits choices t (i :: z) : ℝ) ≤
        (1 + θ / h) * M := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hsum hm)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => (ih ht (hc i hi)).trans_eq ?_
      rw [weight_step]
      unfold M
      ring
    rw [visits, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    refine (add_le_add (one_le_mul_of_one_le_of_one_le h₁ (factors_ge_one hθ.le hs))
      hchildren).trans_eq ?_
    simp only [M, factors, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Positivity and dimension of the lengths in reverse traversal order. -/
theorem Run.order (h : Run G a n u v) :
    (v ++ dual u).reverse.length = (G.input a).length ∧
    ∀ x ∈ (v ++ dual u).reverse, 0 < x := by
  constructor
  · rw [← h.rank_volume.1]
    simp [dual]
  · intro x hx
    obtain ⟨blocks, hb, hs⟩ := h.stable.1.append h.stable.2
    rw [List.mem_reverse, ← hb] at hx
    obtain ⟨b, hb, hx⟩ := List.mem_flatten.mp hx
    exact (hs b hb).2.pos x hx

private theorem factors_reverse (θ : ℝ) (s : List ℝ) : factors θ s.reverse = factors θ s := by
  rw [factors, List.map_reverse, List.prod_reverse, factors]

/-- The balancing width keeps the weight of the root at most `exp (π * D)`. -/
theorem root_weight_le {D : ℕ} {R θ : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R)
    (hθ : 1 ≤ θ) (hw : R / √D ≤ θ) : weight θ (-(R ^ 2)) ≤ exp (π * D) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have ht := zero_lt_one.trans_le hθ
  have hle := (div_le_iff₀ (sqrt_pos_of_pos hd)).mp hw
  have hr := pow_le_pow_left₀ hR hle 2
  rw [mul_pow, sq_sqrt hd.le] at hr
  rw [weight, exp_le_exp, div_le_iff₀ (by positivity)]
  calc
    -π * -(R ^ 2) = π * R ^ 2 := neg_mul_neg _ _
    _ ≤ π * (θ ^ 2 * D) := mul_le_mul_of_nonneg_left hr pi_pos.le
    _ = _ := by ring

/-- The complete tree estimate, including partial assignments at all levels. -/
theorem Run.weighted_visits_le (h : Run G a n u v) (gm : GaussianMass)
    {D : ℕ} {R : ℝ} {choices : List ℤ → Finset ℤ}
    (hd : (G.input a).length = D) (hD : 1 ≤ D) (hR : 0 ≤ R)
    (hw : InBall choices (v ++ dual u).reverse [] (-(R ^ 2))) :
    let θ := max (√D) (R / √D)
    (visits choices (v ++ dual u).reverse [] : ℝ) ≤
       ((D : ℝ) + 1) * exp (π * D) * (2 * θ) ^ D := by
  let θ := max (√D) (R / √D)
  have hs : √D ≤ θ := le_max_left _ _
  have hθ : 1 ≤ θ := (one_le_sqrt.mpr (by exact_mod_cast hD)).trans hs
  have hr := root_weight_le hD hR hθ (le_max_right _ _)
  have hf := h.factors_le hd hθ (sqrt_le_iff.mp hs).2
  have hv := DLog.Enumeration.weighted_visits_le gm (zero_lt_one.trans_le hθ) h.order.2 hw
  rw [h.order.1, hd, factors_reverse] at hv
  exact hv.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hf
    (zero_le_one.trans (factors_ge_one (zero_le_one.trans hθ) (by simpa only [List.mem_reverse] using h.order.2)))
    (by positivity))

/-! ## Absolute convergence and truncation in triangular coordinates -/

/-- One unrestricted integer coefficient per length, in enumeration order. -/
def Coeff : List ℝ → Type
  | [] => Unit
  | _ :: t => ℤ × Coeff t

/-- Squared norm in shifted triangular coordinates. The center at a node may
depend on all previously assigned integer coefficients. -/
def energy (center : List ℤ → ℝ) : (s : List ℝ) → List ℤ → Coeff s → ℝ
  | [], _, _ => 0
  | h :: t, z, (i, p) => (h * ((i : ℝ) - center z)) ^ 2 + energy center t (i :: z) p

/-- Absolute convergence and a product bound on the entire integer lattice. -/
theorem gaussian_mass_le (gm : GaussianMass) {θ : ℝ} (hθ : 0 < θ)
    (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (z : List ℤ) :
    Summable (fun p : Coeff s => weight θ (energy center s z p)) ∧
    (∑' p : Coeff s, weight θ (energy center s z p)) ≤ factors θ s := by
  induction s generalizing z with
  | nil =>
    change Summable (fun _ : Unit => weight θ 0) ∧ (∑' _ : Unit, weight θ 0) ≤ factors θ []
    exact ⟨(hasSum_fintype _).summable, by simp [tsum_fintype, weight, factors]⟩
  | cons h t ih =>
    have hh := hs h (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (by simp [hx])
    let g := sample (θ / h) (center z)
    let f (p : ℤ × Coeff t) := g p.1 * weight θ (energy center t (p.1 :: z) p.2)
    have he : (fun p : Coeff (h :: t) => weight θ (energy center (h :: t) z p)) = f := by
      funext p
      exact weight_step p.1 (center z) _
    obtain ⟨hg, hg'⟩ := gm (div_pos hθ hh) (center z)
    have hmajor := hg.mul_right (factors θ t)
    have hle (i : ℤ) : (∑' p, f (i, p)) ≤ g i * factors θ t := by
      simp only [f, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ih ht (i :: z)).2 (exp_pos _).le
    have hpos : 0 ≤ f := fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le
    have hsum : Summable f := by
      apply (summable_prod_of_nonneg hpos).mpr
      exact ⟨fun i => (ih ht (i :: z)).1.mul_left (g i),
        hmajor.of_nonneg_of_le (fun i => tsum_nonneg fun p => hpos (i, p)) hle⟩
    rw [he]
    refine ⟨hsum, ?_⟩
    change (∑' p : ℤ × Coeff t, f p) ≤ factors θ (h :: t)
    rw [hsum.tsum_prod]
    apply (hsum.prod.tsum_le_tsum hle hmajor).trans
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hg' (zero_le_one.trans (factors_ge_one hθ.le ht))

/-- The omitted scalar magnitudes outside the truncation radius. -/
def outside (R E : ℝ) : ℝ := if R ^ 2 < E then exp (-π * E) else 0

/-- Keep half the exponent for the tail, and broaden the other half to width `θ`. -/
theorem outside_le {θ : ℝ} (hθ : 2 ≤ θ ^ 2) (R E : ℝ) :
    outside R E ≤ exp (-π * R ^ 2 / 2) * weight θ E := by
  rw [outside, weight]
  split
  · rename_i h
    have hpos := (sq_nonneg R).trans h.le
    have h₁ : -π * E / 2 ≤ -π * R ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr pi_pos.le))
        (by norm_num)
    have h₂ : -π * E / 2 ≤ -π * E / θ ^ 2 := by
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (mul_nonneg pi_pos.le hpos) (by norm_num) hθ
    rw [← exp_add, exp_le_exp]
    exact (show -π * E = -π * E / 2 + -π * E / 2 by ring).trans_le (add_le_add h₁ h₂)
  · positivity

theorem gaussian_tail_le (gm : GaussianMass) {θ : ℝ} (hθ : 0 < θ) (hw : 2 ≤ θ ^ 2)
    (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ) :
    Summable (fun p : Coeff s => outside R (energy center s [] p)) ∧
    (∑' p : Coeff s, outside R (energy center s [] p)) ≤
      exp (-π * R ^ 2 / 2) * factors θ s := by
  obtain ⟨hsm, hmass⟩ := gaussian_mass_le gm hθ center hs []
  have hg := hsm.mul_left (exp (-π * R ^ 2 / 2))
  have hle (p : Coeff s) := outside_le hw R (energy center s [] p)
  have ho : Summable (fun p : Coeff s => outside R (energy center s [] p)) :=
    hg.of_nonneg_of_le (fun _ => by unfold outside; split <;> positivity) hle
  refine ⟨ho, (ho.tsum_le_tsum hle hg).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass (exp_pos _).le

/-- Stable blocks give the tail bound with `θ = √D` for every dimension at least two. -/
theorem Run.gaussian_tail_le (h : Run G a n u v) (gm : GaussianMass) {D : ℕ}
    (hd : (G.input a).length = D) (hD : 2 ≤ D) (center : List ℤ → ℝ) (R : ℝ) :
    let s := (v ++ dual u).reverse
    Summable (fun p : Coeff s => outside R (energy center s [] p)) ∧
    (∑' p : Coeff s, outside R (energy center s [] p)) ≤
      exp (-π * R ^ 2 / 2) * (2 * √D) ^ D := by
  have hdim : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : (√D) ^ 2 = (D : ℝ) := sq_sqrt (by positivity)
  have ht : 1 ≤ √D := one_le_sqrt.mpr (by linarith)
  have hf := h.factors_le hd ht hs.ge
  obtain ⟨hsm, hmass⟩ := DLog.Enumeration.gaussian_tail_le gm (zero_lt_one.trans_le ht)
    (hdim.trans_eq hs.symm) center h.order.2 R
  rw [factors_reverse] at hmass
  exact ⟨hsm, hmass.trans (mul_le_mul_of_nonneg_left hf (exp_pos _).le)⟩

/-- Multiplication by arbitrary phases of norm at most one preserves summability
and gives an absolute bound uniform in the phase. -/
private theorem phase_bound {ι : Type*} {g : ι → ℝ} (hg : Summable g)
    (hpos : ∀ p, 0 ≤ g p) {phase : ι → ℂ} (hp : ∀ p, ‖phase p‖ ≤ 1) :
    Summable (fun p => (g p : ℂ) * phase p) ∧
    ‖∑' p, (g p : ℂ) * phase p‖ ≤ ∑' p, g p := by
  have hle (p : ι) : ‖(g p : ℂ) * phase p‖ ≤ g p := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos p)]
    exact mul_le_of_le_one_right (hpos p) (hp p)
  have hnorm := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hnorm.of_norm, (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hg)⟩

/-- The error in a complex Gaussian sum when the closed ball is retained. -/
theorem Run.phase_tail_le (h : Run G a n u v) (gm : GaussianMass) {D : ℕ}
    (hd : (G.input a).length = D) (hD : 2 ≤ D) (center : List ℤ → ℝ) (R : ℝ)
    {phase : Coeff (v ++ dual u).reverse → ℂ} (hp : ∀ p, ‖phase p‖ ≤ 1) :
    let E := energy center (v ++ dual u).reverse []
    let f := fun p => (exp (-π * E p) : ℂ) * phase p
    let kept := fun p => if E p ≤ R ^ 2 then f p else 0
    Summable f ∧ Summable kept ∧
      ‖(∑' p, f p) - ∑' p, kept p‖ ≤ exp (-π * R ^ 2 / 2) * (2 * √D) ^ D := by
  intro E f kept
  have hg : Summable (fun p => exp (-π * E p)) := by
    simpa only [weight, one_pow, div_one, E] using
      (gaussian_mass_le gm zero_lt_one center h.order.2 []).1
  have hf : Summable f := (phase_bound hg (fun _ => (exp_pos _).le) hp).1
  obtain ⟨ho, hb⟩ := h.gaussian_tail_le gm hd hD center R
  have hn (p) : 0 ≤ outside R (E p) := by unfold outside; split <;> positivity
  obtain ⟨hdiff, hnorm⟩ := phase_bound ho hn hp
  have heq : (fun p => (outside R (E p) : ℂ) * phase p) = fun p => f p - kept p := by
    funext p
    by_cases he : E p ≤ R ^ 2
    · simp [outside, kept, he, he.not_gt]
    · simp [outside, f, kept, he, lt_of_not_ge he]
  change Summable (fun p => (outside R (E p) : ℂ) * phase p) at hdiff
  rw [heq] at hdiff
  have hk : Summable kept := (hf.sub hdiff).congr (fun _ => sub_sub_cancel _ _)
  refine ⟨hf, hk, ?_⟩
  rw [← hf.tsum_sub hk, ← heq]
  exact hnorm.trans hb

end

end DLog.Enumeration
