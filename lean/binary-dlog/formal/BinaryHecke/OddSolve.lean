import BinaryLog.Linear

/-!
# A homogeneous solution primitive on the scalar coordinates

Elimination stores the full columns, including the unknown function.
The merge tests only scalar entries. The resulting dual vector vanishes
on all function coordinates. This gives a Bézout witness for the scalar
projection even when the kernel has additional free directions.
-/

namespace BinaryHecke.OddSolve

open BinaryLog.Linear

variable {m : ℕ} {F I J : Type*}

/-- All unknowns are retained for elimination. -/
def columns (fs : List F) (ops : List I) : List (F ⊕ I) :=
  fs.map Sum.inl ++ ops.map Sum.inr

theorem columns_cover {fs : List F} {ops : List I}
    (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) : ∀ j, j ∈ columns fs ops := by
  rintro (f|i) <;> simp [columns,hf,hi]

variable [Fintype F] [Fintype I] [DecidableEq F] [DecidableEq I]
  {cols : List (F ⊕ I)} {ops : List I}

/-- No merge adds a dual coordinate from the left summand. -/
theorem dual_left (hc : ∀ j, j ∈ cols)
    (xs : List (Column m (F ⊕ I) × (F ⊕ I)))
    (hs : ∀ z ∈ xs, ∃ i, z.2 = Sum.inr i) (f : F) :
    (gather cols xs).2.read (Sum.inl f) = 0 := by
  induction xs with
  | nil => simp only [gather,read_save hc,Pi.zero_apply]
  | cons z xs ih =>
    rcases z with ⟨v,j⟩
    obtain ⟨i,hi⟩ := hs _ (List.mem_cons_self ..)
    change j = Sum.inr i at hi
    subst j
    have hzero := ih (fun a h => hs a (List.mem_cons_of_mem _ h))
    simp [gather,merge,read_save hc,hzero]

/-- The full dot product is the projected dot product whenever the
left summand of the dual vector is zero. -/
theorem pairing_right {t : State m (F ⊕ I)} (h : ∀ f, t.2.read (Sum.inl f) = 0) :
    pairing t = (t.2.read ∘ Sum.inr) ⬝ᵥ (t.1.read ∘ Sum.inr) := by
  simp [pairing,dotProduct,Fintype.sum_sum_type,h]

/-- The projected pairing is a unit whenever it can be a unit. Neither
the rank of the kernel nor the factorization of m is needed. -/
theorem pairing_unit_right [NeZero m] (hc : ∀ j, j ∈ cols) (hi : ∀ i, i ∈ ops)
    {vs : List (Column m (F ⊕ I))}
    (hex : ∃ x : Vec m (F ⊕ I), ∃ w : Vec m I, x ∈ space vs ∧ w ⬝ᵥ (x ∘ Sum.inr) = 1) :
    IsUnit (pairing (gather cols (vs.product (ops.map Sum.inr)))) := by
  let d := pairing (gather cols (vs.product (ops.map Sum.inr)))
  suffices hd : d.val.Coprime m by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hd
  apply Nat.coprime_of_dvd
  intro p hp hd h
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom h (ZMod p)
  have hz : φ d = 0 := by
    rw [show φ = ZMod.castHom h (ZMod p) from rfl,ZMod.castHom_apply,
      ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hd
  have hv (v : Column m (F ⊕ I)) (hmem : v ∈ vs) (i : I) :
      φ (v.read (Sum.inr i)) = 0 :=
    gather_zero hc h hz (v,Sum.inr i)
      (List.mem_product.mpr ⟨hmem,List.mem_map.mpr ⟨i,hi i,rfl⟩⟩)
  obtain ⟨x,w,hx,hw⟩ := hex
  have hzero : ∀ i, φ (x (Sum.inr i)) = 0 := by
    refine space_induct (P := fun y => ∀ i, φ (y (Sum.inr i)) = 0) hx hv (by simp) ?_ ?_
    · intro y z hy hz' i
      rw [Pi.add_apply,map_add,hy,hz',zero_add]
    · intro a y hy i
      rw [Pi.smul_apply,smul_eq_mul,map_mul,hy,mul_zero]
  have hsum := congrArg φ hw
  simp only [dotProduct,Function.comp_apply,map_sum,map_mul,hzero,mul_zero,
    Finset.sum_const_zero,map_one] at hsum
  exact zero_ne_one hsum

/-- Return the entire vector and a dual row just on the scalar block. -/
def solve (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) :
    Vec m (F ⊕ I) × Vec m I :=
  let cs := columns fs ops
  let vs := kernel R cs rows
  let t := gather cs (vs.product (ops.map Sum.inr))
  (t.1.read,(pairing t)⁻¹ • (t.2.read ∘ Sum.inr))

theorem solve_correct [NeZero m] (R : J → Vec m (F ⊕ I))
    (rows : List J) (fs : List F) (ops : List I)
    (hr : ∀ j, j ∈ rows) (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops)
    (hex : ∃ x : Vec m (F ⊕ I), ∃ w : Vec m I,
      (∀ j, R j ⬝ᵥ x = 0) ∧ w ⬝ᵥ (x ∘ Sum.inr) = 1) :
    (∀ j, R j ⬝ᵥ (solve R rows fs ops).1 = 0) ∧
      (solve R rows fs ops).2 ⬝ᵥ ((solve R rows fs ops).1 ∘ Sum.inr) = 1 := by
  let cs := columns fs ops
  let vs := kernel R cs rows
  let t := gather cs (vs.product (ops.map Sum.inr))
  have hc : ∀ j, j ∈ cs := columns_cover hf hi
  obtain ⟨x,w,hx,hw⟩ := hex
  have hx' : x ∈ space vs := (kernel_iff R hr hc x).mpr hx
  have hu : IsUnit (pairing t) := pairing_unit_right hc hi ⟨x,w,hx',hw⟩
  have ht : t.1.read ∈ space vs := gather_mem hc vs _ (by
    rintro ⟨v,i⟩ h
    exact (List.mem_product.mp h).1)
  have hz : ∀ f, t.2.read (Sum.inl f) = 0 := dual_left hc _ (by
    rintro ⟨v,j⟩ h
    obtain ⟨i,_,he⟩ := List.mem_map.mp (List.mem_product.mp h).2
    exact ⟨i,he.symm⟩)
  refine ⟨(kernel_iff R hr hc _).mp ht,?_⟩
  change ((pairing t)⁻¹ • (t.2.read ∘ Sum.inr)) ⬝ᵥ (t.1.read ∘ Sum.inr) = 1
  rw [smul_dotProduct,smul_eq_mul,← pairing_right hz]
  exact ZMod.inv_mul_of_unit _ hu

/-- Exact lengths of the spanning list and the coordinate test list. -/
theorem sizes (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) :
    let vs := kernel R (columns fs ops) rows
    vs.length = fs.length + ops.length + rows.length ∧
      (vs.product (ops.map (Sum.inr : I → F ⊕ I))).length =
        (fs.length + ops.length + rows.length) * ops.length := by
  intro vs
  have hv : vs.length = fs.length+ops.length+rows.length := by
    rw [show vs = kernel R (columns fs ops) rows from rfl,kernel_length]
    simp [columns]
  refine ⟨hv,?_⟩
  exact (List.length_product _ _).trans (by rw [hv,List.length_map])

/-- Finite acceptance check, valid also for systems with no solution
having primitive scalar component. -/
def accepts (R : J → Vec m (F ⊕ I)) (rows : List J)
    (t : Vec m (F ⊕ I) × Vec m I) : Bool :=
  rows.all (fun j => decide (R j ⬝ᵥ t.1 = 0)) && decide (t.2 ⬝ᵥ (t.1 ∘ Sum.inr) = 1)

omit [DecidableEq F] [DecidableEq I] in
theorem accepts_iff (R : J → Vec m (F ⊕ I)) (rows : List J) (hr : ∀ j, j ∈ rows)
    (t : Vec m (F ⊕ I) × Vec m I) :
    accepts R rows t = true ↔ (∀ j, R j ⬝ᵥ t.1 = 0) ∧ t.2 ⬝ᵥ (t.1 ∘ Sum.inr) = 1 := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,hr,forall_true_left]

theorem accepts_solve_iff [NeZero m] (R : J → Vec m (F ⊕ I))
    (rows : List J) (fs : List F) (ops : List I)
    (hr : ∀ j, j ∈ rows) (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    accepts R rows (solve R rows fs ops) = true ↔
      ∃ x : Vec m (F ⊕ I), ∃ w : Vec m I,
        (∀ j, R j ⬝ᵥ x = 0) ∧ w ⬝ᵥ (x ∘ Sum.inr) = 1 := by
  rw [accepts_iff _ _ hr]
  exact ⟨fun h => ⟨_,_,h⟩,solve_correct R rows fs ops hr hf hi⟩

end BinaryHecke.OddSolve
