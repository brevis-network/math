import BinaryCircle.Pivot

/-!
# A fixed number of columns for a composite-modulus homogeneous system

The first column is successively paired with each of the others. All
cleared columns are retained. Multiplying the first column by the exact
annihilator step then imposes the new equation. If all evaluations were
zero the update is skipped. No new column is appended.
-/

namespace BinaryCircle.Stream

open BinaryLog.Linear

variable {m : ℕ} {I J : Type*}

/-- Retain the running first column and emit each cleared column. -/
def sweep (r : Vec m I) (u : Column m I) :
    List (Column m I) → Column m I × List (Column m I)
  | [] => (u, [])
  | v :: vs =>
    let p := Stream.pivot r u v
    let t := sweep r p.1 vs
    (t.1, p.2 :: t.2)

theorem sweep_length (r : Vec m I) (u : Column m I) (vs : List (Column m I)) :
    (sweep r u vs).2.length = vs.length := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp only [sweep, List.length_cons, ih]

/-- Generator of the annihilator of z in the coefficient ring. -/
def stride (z : ZMod m) : ZMod m := ((m / m.gcd z.val : ℕ) : ZMod m)

theorem stride_zero [NeZero m] (z : ZMod m) : stride z * z = 0 := by
  let g := m.gcd z.val
  have hdiv : m ∣ m/g * z.val := by
    obtain ⟨t, ht⟩ : g ∣ z.val := Nat.gcd_dvd_right _ _
    refine ⟨t, ?_⟩
    rw [ht, ← mul_assoc, Nat.div_mul_cancel (show g ∣ m from Nat.gcd_dvd_left _ _)]
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at hh

theorem stride_iff [NeZero m] (a z : ZMod m) :
    a*z = 0 ↔ ∃ b : ZMod m, a = b * stride z := by
  refine ⟨fun he => ?_, fun ⟨b,hb⟩ => by rw [hb, mul_assoc, stride_zero, mul_zero]⟩
  let g := m.gcd z.val
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgz : g ∣ z.val := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgm (NeZero.pos _)
  have hd : m ∣ a.val * z.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, he]
  have hstep : m/g ∣ a.val * (z.val/g) := by
    apply Nat.dvd_of_mul_dvd_mul_right hg
    rw [Nat.div_mul_cancel hgm, Nat.mul_assoc, Nat.div_mul_cancel hgz]
    exact hd
  obtain ⟨b,hb⟩ := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right hstep
  refine ⟨b, ?_⟩
  rw [stride, mul_comm, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]

/-- Scale the running first column, using one more synchronized pass. -/
def scale (r : Vec m I) (u : Column m I) : Column m I :=
  combine (stride (hit r u)) 0 u u

/-- A row needs a basis update exactly when it hits some current column. -/
def active (r : Vec m I) (vs : List (Column m I)) : Bool :=
  vs.any fun v => decide (hit r v ≠ 0)

def clear (r : Vec m I) : List (Column m I) → List (Column m I)
  | [] => []
  | u::vs =>
    let t := sweep r u vs
    scale r t.1 :: t.2

def update (r : Vec m I) (vs : List (Column m I)) : List (Column m I) :=
  if active r vs then clear r vs else vs

def process (R : J → Vec m I) (vs : List (Column m I)) (rows : List J) :
    List (Column m I) :=
  rows.foldl (fun us j => update (R j) us) vs

@[simp] theorem clear_length (r : Vec m I) (vs : List (Column m I)) :
    (clear r vs).length = vs.length := by
  cases vs <;> simp [clear, sweep_length]

@[simp] theorem update_length (r : Vec m I) (vs : List (Column m I)) :
    (update r vs).length = vs.length := by
  unfold update
  split <;> simp

@[simp] theorem process_length (R : J → Vec m I) (vs : List (Column m I)) (rows : List J) :
    (process R vs rows).length = vs.length := by
  induction rows generalizing vs with
  | nil => rfl
  | cons j js ih => exact (ih (update (R j) vs)).trans (update_length _ _)

variable {cols : List I} {u : Column m I} {vs : List (Column m I)}

theorem stored_cons : StoredList cols (u::vs) ↔ Stored cols u ∧ StoredList cols vs :=
  List.forall_mem_cons

variable [DecidableEq I]

theorem span_swap (u v : Column m I) (vs : List (Column m I)) :
    space (u::v::vs) = space (v::u::vs) := by
  rw [span_cons, span_cons v vs, span_cons v, span_cons u vs, sup_left_comm]

theorem span_prepend (u : Column m I) {vs ws : List (Column m I)} (he : space vs = space ws) :
    space (u::vs) = space (u::ws) := by rw [span_cons, span_cons u ws, he]

theorem mem_span_cons (x : Vec m I) :
    x ∈ space (u::vs) ↔ ∃ a : ZMod m, ∃ y ∈ space vs, a • u.read + y = x := by
  rw [span_cons, Submodule.mem_sup]
  constructor
  · rintro ⟨z,hz,y,hy,he⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a,y,hy,he⟩
  · rintro ⟨a,y,hy,he⟩
    exact ⟨_, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, y, hy, he⟩

variable [Fintype I]

/-- A row vanishing on the stored columns vanishes on their entire span. -/
theorem span_zero (r : Vec m I) (hz : ∀ v ∈ vs, r ⬝ᵥ v.read = 0)
    {x : Vec m I} (hx : x ∈ space vs) : r ⬝ᵥ x = 0 := by
  refine space_induct (P := fun y => r ⬝ᵥ y = 0) hx hz (dotProduct_zero _) ?_ ?_
  · intro a b ha hb
    rw [dotProduct_add, ha, hb, zero_add]
  · intro a y hy
    rw [dotProduct_smul, hy, smul_zero]

theorem active_iff (hc : Layout cols) (r : Vec m I) (hv : StoredList cols vs) :
    active r vs = true ↔ ∃ x ∈ space vs, r ⬝ᵥ x ≠ 0 := by
  simp only [active, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v,ht,he⟩
    rw [hit_eq hc r (hv v ht)] at he
    exact ⟨_, read_mem ht, he⟩
  · rintro ⟨x,hx,he⟩
    by_contra! hh
    apply he
    exact span_zero r (fun v ht => (hit_eq hc r (hv v ht)).symm.trans (hh v ht)) hx

variable [NeZero m]

/-- The sweep preserves the old span, with all but the first column
now in the kernel of the incoming row. -/
theorem sweep_spec (hc : Layout cols) (r : Vec m I)
    (hu : Stored cols u) (hv : StoredList cols vs) :
    let t := sweep r u vs
    Stored cols t.1 ∧ StoredList cols t.2 ∧
    space (t.1::t.2) = space (u::vs) ∧ ∀ v ∈ t.2, r ⬝ᵥ v.read = 0 := by
  induction vs generalizing u with
  | nil => exact ⟨hu, hv, rfl, by simp [sweep]⟩
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := stored_cons.mp hv
    let p := Stream.pivot r u v
    let t := sweep r p.1 vs
    obtain ⟨hp₁, hp₂, hspan, _, hz⟩ := Stream.pivot_spec hc r hu hv vs
    obtain ⟨ht₁, ht₂, he, ht⟩ := ih hp₁ hvs
    refine ⟨ht₁, stored_cons.mpr ⟨hp₂, ht₂⟩, ?_, List.forall_mem_cons.mpr ⟨hz, ht⟩⟩
    exact (span_swap t.1 p.2 t.2).trans ((span_prepend p.2 he).trans
      ((span_swap p.2 p.1 vs).trans hspan))

omit [NeZero m] in
theorem scale_read (hc : Layout cols) (r : Vec m I) (hu : Stored cols u) :
    (scale r u).read = stride (r ⬝ᵥ u.read) • u.read := by
  rw [scale, read_combine hc hu hu, hit_eq hc r hu, zero_smul, add_zero]

theorem scale_iff (hc : Layout cols) (r : Vec m I) (hu : Stored cols u)
    (hz : ∀ v ∈ vs, r ⬝ᵥ v.read = 0) (x : Vec m I) :
    x ∈ space (scale r u :: vs) ↔ x ∈ space (u::vs) ∧ r ⬝ᵥ x = 0 := by
  rw [mem_span_cons, mem_span_cons, scale_read hc r hu]
  constructor
  · rintro ⟨a,y,hy,rfl⟩
    rw [← mul_smul]
    refine ⟨⟨_,y,hy,rfl⟩, ?_⟩
    rw [dotProduct_add, span_zero r hz hy, add_zero, dotProduct_smul, smul_eq_mul,
      mul_assoc, stride_zero, mul_zero]
  · rintro ⟨⟨a,y,hy,rfl⟩, he⟩
    rw [dotProduct_add, span_zero r hz hy, add_zero, dotProduct_smul, smul_eq_mul,
      stride_iff] at he
    obtain ⟨b, rfl⟩ := he
    exact ⟨b,y,hy,by rw [mul_smul]⟩

theorem clear_spec (hc : Layout cols) (r : Vec m I) (hv : StoredList cols vs) :
    StoredList cols (clear r vs) ∧
    ∀ x, x ∈ space (clear r vs) ↔ x ∈ space vs ∧ r ⬝ᵥ x = 0 := by
  cases vs with
  | nil =>
    refine ⟨hv, fun x => ⟨fun hx => ⟨hx, span_zero (vs := []) r (by simp) hx⟩, fun hx => hx.1⟩⟩
  | cons u vs =>
    obtain ⟨hu,hvs⟩ := stored_cons.mp hv
    obtain ⟨ht₁, ht₂, he, hz⟩ := sweep_spec hc r hu hvs
    refine ⟨stored_cons.mpr ⟨ht₁.combine ht₁ _ _, ht₂⟩, fun x => ?_⟩
    rw [clear, scale_iff hc r ht₁ hz, he]

/-- The exact effect of a row, including the early-exit branch. -/
theorem update_spec (hc : Layout cols) (r : Vec m I) (hv : StoredList cols vs) :
    StoredList cols (update r vs) ∧
    ∀ x, x ∈ space (update r vs) ↔ x ∈ space vs ∧ r ⬝ᵥ x = 0 := by
  unfold update
  split
  · exact clear_spec hc r hv
  · rename_i ha
    exact ⟨hv, fun x => ⟨fun hx => ⟨hx, by
      by_contra he
      exact ha ((active_iff hc r hv).mpr ⟨x,hx,he⟩)⟩, fun hx => hx.1⟩⟩

theorem process_spec (R : J → Vec m I) (hc : Layout cols) (hv : StoredList cols vs)
    (rows : List J) :
    StoredList cols (process R vs rows) ∧
    ∀ x, x ∈ space (process R vs rows) ↔ x ∈ space vs ∧ ∀ j ∈ rows, R j ⬝ᵥ x = 0 := by
  induction rows generalizing vs with
  | nil => exact ⟨hv, fun x => by simp [process]⟩
  | cons j js ih =>
    obtain ⟨hv', hu⟩ := update_spec hc (R j) hv
    obtain ⟨hw, ht⟩ := ih hv'
    refine ⟨hw, fun x => ?_⟩
    change x ∈ space (process R (update (R j) vs) js) ↔ _
    rw [ht, hu, List.forall_mem_cons, and_assoc]

omit [NeZero m] [Fintype I] in
theorem stored_standard (cols : List I) : StoredList cols (standard m cols) := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨_,rfl⟩

/-- Start with the identity matrix and process the rows in the supplied
order. The number of columns is independent of the number of rows. -/
def kernel (R : J → Vec m I) (cols : List I) (rows : List J) :=
  process R (standard m cols) rows

omit [NeZero m] [Fintype I] in
theorem kernel_length (R : J → Vec m I) (cols : List I) (rows : List J) :
    (Stream.kernel R cols rows).length = cols.length := by
  rw [Stream.kernel, process_length, standard, List.length_map]

theorem kernel_stored (R : J → Vec m I) (hc : Layout cols) (rows : List J) :
    StoredList cols (Stream.kernel R cols rows) :=
  (process_spec R hc (stored_standard cols) rows).1

theorem kernel_iff (R : J → Vec m I) (hc : Layout cols) {rows : List J}
    (hr : ∀ j, j ∈ rows) (x : Vec m I) :
    x ∈ space (Stream.kernel R cols rows) ↔ ∀ j, R j ⬝ᵥ x = 0 := by
  rw [Stream.kernel, (process_spec R hc (stored_standard cols) rows).2]
  exact ⟨fun h j => h.2 j (hr j), fun h => ⟨standard_all hc.cover x, fun j _ => h j⟩⟩

end BinaryCircle.Stream
