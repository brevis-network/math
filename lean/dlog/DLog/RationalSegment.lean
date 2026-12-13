import DLog.Canonical

/-!
# Rational certificates for contiguous blocks and prefix cuts

The input consists of squared positive Gram–Schmidt lengths. All executable
operations use rational and natural arithmetic. No square roots are computed.
-/

namespace DLog.RationalSegment

private def block : List ℚ → Bool
  | [] => true
  | q :: b =>
    let d := b.length + 1
    decide (q ^ d ≤ (d : ℚ) ^ d * (q * b.prod))

/-- Reject nonpositive entries and test every nonempty contiguous block by
squaring both sides of the Minkowski bound. -/
def check (s : List ℚ) : Bool :=
  s.all (fun q => decide (0 < q)) && s.tails.all (fun t => t.inits.all block)

theorem positive_of_check {s : List ℚ} (h : check s = true) : ∀ q ∈ s, 0 < q := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

private def squared : List ℝ → Prop
  | [] => True
  | q :: b => q ^ (b.length + 1) ≤
      ((b.length : ℝ) + 1) ^ (b.length + 1) * (q * b.prod)

private theorem block_cast (s : List ℚ) :
    block s = true ↔ squared (s.map (Rat.cast : ℚ → ℝ)) := by
  cases s with
  | nil => simp [block, squared]
  | cons q b =>
    simp only [block, List.map_cons, squared, List.length_map, decide_eq_true_eq,
      ← Rat.cast_list_prod]
    exact_mod_cast Iff.rfl

private def segments {α : Type} (P : List α → Prop) (s : List α) : Prop :=
  ∀ t ∈ s.tails, ∀ b ∈ t.inits, P b

private theorem segments_map {α β : Type} (P : List β → Prop) (f : α → β) (s : List α) :
    segments P (s.map f) ↔ segments (fun b => P (b.map f)) s := by
  simp only [segments, List.map_tails, List.map_inits, List.forall_mem_map]

private theorem prod_sq (b : List ℝ) : (b.map fun x => x ^ 2).prod = b.prod ^ 2 := by
  induction b with
  | nil => simp
  | cons x t ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons, mul_pow]

private theorem half_sq (k : ℕ) :
    (((k : ℝ) + 1) ^ (((k : ℝ) + 1) / 2)) ^ (2 : ℕ) =
      ((k : ℝ) + 1) ^ (k + 1) := by
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k : ℝ) + 1),
    show ((k : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private theorem squared_iff {a : ℝ} {b : List ℝ} (ha : 0 < a) (hb : ∀ x ∈ b, 0 < x) :
    squared ((a :: b).map fun x => x ^ 2) ↔
    a ^ (b.length + 1) ≤ ((b.length : ℝ) + 1) ^ (((b.length : ℝ) + 1) / 2) * (a * b.prod) := by
  have hp := List.prod_pos hb
  rw [List.map_cons, squared, List.length_map, prod_sq, pow_right_comm a, ← mul_pow,
    ← half_sq, ← mul_pow, sq_le_sq₀ (by positivity) (by positivity)]

private theorem squared_segments {t : List ℝ} (ht : ∀ x ∈ t, 0 < x) :
    segments squared (t.map fun x => x ^ 2) ↔ Enumeration.SegmentBound t := by
  rw [segments_map]
  constructor
  · intro h left a b right he
    subst t
    have ha : 0 < a := ht a (by simp)
    have hb : ∀ x ∈ b, 0 < x := fun x hx => ht x (by simp [hx])
    exact (squared_iff ha hb).mp (h ((a :: b) ++ right)
      ((List.mem_tails ..).mpr (List.suffix_append ..)) (a :: b)
      ((List.mem_inits ..).mpr (List.prefix_append ..)))
  · intro h v hv w hw
    obtain ⟨left, hleft⟩ := (List.mem_tails ..).mp hv
    obtain ⟨right, hright⟩ := (List.mem_inits ..).mp hw
    subst t
    subst v
    cases w with
    | nil => trivial
    | cons a b =>
      have ha : 0 < a := ht a (by simp)
      have hb : ∀ x ∈ b, 0 < x := fun x hx => ht x (by simp [hx])
      exact (squared_iff ha hb).mpr (h left a b right rfl)

theorem check_iff (s : List ℚ) {t : List ℝ} (ht : ∀ x ∈ t, 0 < x)
    (hs : s.map (Rat.cast : ℚ → ℝ) = t.map (fun x => x ^ 2)) :
    check s = true ↔ Enumeration.SegmentBound t := by
  have hpos : ∀ q ∈ s, 0 < q := by
    intro q hq
    have hmem : (q : ℝ) ∈ t.map (fun x => x ^ 2) := hs ▸ List.mem_map_of_mem hq
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
    rw [← Rat.cast_pos (K := ℝ), ← he]
    exact pow_pos (ht x hx) _
  rw [← squared_segments ht, ← hs, segments_map]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, block_cast,
    segments, and_iff_right hpos]

/-- Return both the cut index and the corresponding squared prefix volume. -/
private def scan : List ℚ → ℕ × ℚ
  | [] => (0, 1)
  | q :: t =>
    let (k, v) := scan t
    let p := q * v
    if p < 1 then (k + 1, p) else (0, 1)

/-- The index of the earliest minimum prefix volume, including the empty prefix. -/
def cut (s : List ℚ) : ℕ := (scan s).1

private theorem scan_spec (s : List ℚ) {t : List ℝ} (ht : ∀ x ∈ t, 0 < x)
    (hs : s.map (Rat.cast : ℚ → ℝ) = t.map (fun x => x ^ 2)) :
    (scan s).1 = (Canonical.cut t).1.length ∧
      ((scan s).2 : ℝ) = (Canonical.cut t).1.prod ^ 2 := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [scan, Canonical.cut]
    | cons => simp at hs
  | cons q s ih =>
    cases t with
    | nil => simp at hs
    | cons x t =>
      obtain ⟨hx, hst⟩ := List.cons.inj hs
      have hp : 0 < x := ht x (by simp)
      have ht' : ∀ y ∈ t, 0 < y := fun y hy => ht y (by simp [hy])
      have hb := (Canonical.cut_spec ht').2.isPrefix
      have hv : 0 < (Canonical.cut t).1.prod :=
        List.prod_pos (fun y hy => ht' y (hb.subset hy))
      specialize ih ht' hst
      rw [scan, Canonical.cut]
      generalize scan s = u at ih ⊢
      generalize Canonical.cut t = w at ih hv ⊢
      obtain ⟨k, v⟩ := u
      obtain ⟨b, r⟩ := w
      dsimp only at ih hv ⊢
      have he : ((q * v : ℚ) : ℝ) = (x * b.prod) ^ 2 := by
        rw [Rat.cast_mul, hx, ih.2, mul_pow]
      have hlt : q * v < 1 ↔ x * b.prod < 1 := by
        rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, he]
        simpa only [one_pow] using sq_lt_sq₀ (mul_pos hp hv).le (zero_le_one : (0 : ℝ) ≤ 1)
      simp only [hlt, ih.1]
      split <;> simp [he]

theorem cut_eq (s : List ℚ) {t : List ℝ} (ht : ∀ x ∈ t, 0 < x)
    (hs : s.map (Rat.cast : ℚ → ℝ) = t.map (fun x => x ^ 2)) :
    cut s = (Canonical.cut t).1.length :=
  (scan_spec s ht hs).1

end DLog.RationalSegment
