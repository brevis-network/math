import BinaryKummer.Canonical
import BinaryLog.Linear
import BinaryLog.PrimePowerCost

/-!
# Solving the composite relation matrix in the Kummer transfer

Both the norm-one circle and the matrix rows are enumerated in the
given small-field labellings. The trace map is evaluated by a search
through the base field. The linear algorithm produces the two vectors
appearing in the correctness criterion.
-/

namespace BinaryKummer.Family

open BinaryLog Polynomial

variable {a s q b j m d N : ℕ} {I L F K U : Type*} [Field I] [Field L]
  [Field F] [Field K] [CommGroup U] [DecidableEq I] [DecidableEq L]

namespace Enumerate

private theorem mem_elements {X : Type*} (f : X ≃ Fin N) (x : X) :
    x ∈ Search.elements f :=
  List.mem_map.mpr ⟨f x,List.mem_finRange _,f.symm_apply_apply _⟩

private theorem filter_length {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X ≃ Fin N) (g : X → Option Y) (v : Y → X)
    (hg : ∀ y, g (v y) = some y) (hv : ∀ x y, g x = some y → v y = x) :
    ((Search.elements f).filterMap g).length = Fintype.card Y := by
  have h : ((Search.elements f).filterMap g).Nodup := by
    apply List.Nodup.filterMap
    · exact fun x y z hx hy => (hv x z hx).symm.trans (hv y z hy)
    · exact (List.nodup_finRange _).map f.symm.injective
  have he : ((Search.elements f).filterMap g).toFinset = Finset.univ := by
    ext y
    exact iff_of_true (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨v y,mem_elements f _,hg y⟩)) (Finset.mem_univ _)
  rw [← List.toFinset_card_of_nodup h,he,Finset.card_univ]

def asUnit (x : I) : Option Iˣ :=
  if h : x ≠ 0 then some (Units.mk0 x h) else none

def asPoint (q : ℕ) (x : L) : Option (rootsOfUnity (q+1) L) :=
  if h : x ≠ 0 ∧ x^(q+1) = 1 then
    some ⟨Units.mk0 x h.1,(mem_rootsOfUnity' _ _).mpr h.2⟩
  else none

private theorem asUnit_val (u : Iˣ) : asUnit (u : I) = some u := by
  rw [asUnit,dif_pos u.ne_zero]
  exact congrArg some (Units.ext rfl)

private theorem asPoint_val (u : rootsOfUnity (q+1) L) :
    asPoint q (Realize.inclusion q L u) = some u := by
  have hn : Realize.inclusion q L u ≠ 0 := (u : Lˣ).ne_zero
  have hp : Realize.inclusion q L u ^ (q+1) = 1 := (mem_rootsOfUnity' _ _).mp u.property
  rw [asPoint,dif_pos ⟨hn,hp⟩]
  exact congrArg some (Realize.inclusion_injective rfl)

def units (idx : I ≃ Fin N) : List Iˣ := (Search.elements idx).filterMap asUnit

def points (q : ℕ) (coeff : L ≃ Fin (q^2)) : List (rootsOfUnity (q+1) L) :=
  (Search.elements coeff).filterMap (asPoint q)

theorem mem_units (idx : I ≃ Fin N) (u : Iˣ) : u ∈ units idx :=
  List.mem_filterMap.mpr ⟨(u : I),mem_elements idx _,asUnit_val u⟩

theorem mem_points (coeff : L ≃ Fin (q^2)) (u : rootsOfUnity (q+1) L) :
    u ∈ points q coeff :=
  List.mem_filterMap.mpr ⟨Realize.inclusion q L u,mem_elements coeff _,asPoint_val u⟩

theorem units_length [Fintype I] (hI : Fintype.card I = q) (idx : I ≃ Fin N) :
    (units idx).length = q-1 := by
  rw [units,filter_length idx asUnit Units.val asUnit_val,Fintype.card_units,hI]
  intro x y h
  unfold asUnit at h
  split at h
  · rw [← Option.some.inj h]; rfl
  · contradiction

theorem points_length [Fintype L] (hL : Fintype.card L = q^2) (coeff : L ≃ Fin (q^2)) :
    (points q coeff).length = q+1 := by
  let _ := Realize.enumeration q L
  rw [points,filter_length coeff (asPoint q) (Realize.inclusion q L) asPoint_val,
    ← Nat.card_eq_fintype_card,Realize.card hL]
  intro x y h
  unfold asPoint at h
  split at h
  · rw [← Option.some.inj h]; rfl
  · contradiction

/-- The four blocks of the relation system. -/
def rows (idx : I ≃ Fin N) (cols : List U) : List (Row I U) :=
  cols.map Sum.inl ++ cols.map (fun i => .inr (.inl i)) ++
    cols.map (fun i => .inr (.inr (.inl i))) ++
    ((units idx).product cols).map (fun z => .inr (.inr (.inr z)))

omit [CommGroup U] in
theorem mem_rows (idx : I ≃ Fin N) {cols : List U} (hc : ∀ i, i ∈ cols)
    (r : Row I U) : r ∈ rows idx cols := by
  rcases r with i | i | i | ⟨t,i⟩ <;> simp [rows,hc,mem_units]

omit [CommGroup U] in
theorem rows_length [Fintype I] (hI : Fintype.card I = q) (idx : I ≃ Fin N)
    (cols : List U) : (rows idx cols).length = (q+2)*cols.length := by
  have h := Fintype.one_lt_card (α := I)
  rw [hI] at h
  have hp : ((units idx).product cols).length = (units idx).length * cols.length :=
    List.length_product _ _
  simp only [rows,List.length_append,List.length_map,hp,units_length hI]
  rw [show q+2 = (q-1)+3 by omega,Nat.add_mul]
  omega

/-- Recover the unique preimage of the quadratic trace in the given labelling. -/
def traceAt (idx : I ≃ Fin N) (e : I →+* L) (u : rootsOfUnity (q+1) L) : I :=
  ((Search.elements idx).find? (fun x =>
    decide (e x = Realize.inclusion q L u + Realize.inclusion q L u⁻¹))).getD 0

variable [Fintype I]

omit [DecidableEq I] in
theorem traceAt_spec (hI : Fintype.card I = q) (idx : I ≃ Fin N) (e : I →+* L)
    (u : rootsOfUnity (q+1) L) :
    e (traceAt idx e u) = Realize.inclusion q L u + Realize.inclusion q L u⁻¹ := by
  obtain ⟨t,ht⟩ := (Realize.trace hI e u).exists
  obtain ⟨x,hx,hx'⟩ := Search.first_valid idx
    (fun x => decide (e x = Realize.inclusion q L u + Realize.inclusion q L u⁻¹))
    ⟨t,decide_eq_true ht⟩
  rw [traceAt,hx,Option.getD_some]
  exact of_decide_eq_true hx'

def circle (hI : Fintype.card I = q) (idx : I ≃ Fin N) (e : I →+* L) :
    Circle I L (rootsOfUnity (q+1) L) q where
  e := e
  u := Realize.inclusion q L
  inj := Realize.inclusion_injective
  conj := Realize.inclusion_conj
  tr := traceAt idx e
  tr_eq := traceAt_spec hI idx e

omit [DecidableEq I] in
theorem circle_eq (hI : Fintype.card I = q) (idx : I ≃ Fin N) (e : I →+* L) :
    circle hI idx e = Realize.circle hI e := by
  have h : (circle hI idx e).tr = (Realize.circle hI e).tr := by
    funext u
    apply e.injective
    exact ((circle hI idx e).tr_eq u).trans ((Realize.circle hI e).tr_eq u).symm
  unfold circle Realize.circle
  congr 1

end Enumerate

section Matrix

variable [Fintype I] [Fintype U] [DecidableEq U] {c g : Iˣ}

/-- The public linear computation. Neither a factorization nor a
basis of the quotient is required. -/
def matrixPair (D : Global.Data m q d g c) (A : Circle I L U q)
    (idx : I ≃ Fin N) (cols : List U) : (U → ZMod m) × (U → ZMod m) :=
  Linear.solve (D.rows A) (Enumerate.rows idx cols) cols

omit [DecidableEq L] in
theorem matrixPair_valid [NeZero m] (D : Global.Data m q d g c) (A : Circle I L U q)
    (idx : I ≃ Fin N) (cols : List U) (hc : ∀ i, i ∈ cols)
    (hex : ∃ x w, D.Valid A x w) :
    D.Valid A (matrixPair D A idx cols).1 (matrixPair D A idx cols).2 :=
  Linear.solve_correct (D.rows A) _ _ (Enumerate.mem_rows idx hc) hc hex

omit [DecidableEq L] in
/-- The number of columns after elimination and the number of pairs
passed to the primitive-vector computation. -/
theorem matrix_sizes (D : Global.Data m q d g c) (A : Circle I L U q)
    (hI : Fintype.card I = q) (idx : I ≃ Fin N) (cols : List U)
    (hl : cols.length = q+1) :
    let vs := Linear.kernel (D.rows A) cols (Enumerate.rows idx cols)
    vs.length = (q+3)*(q+1) ∧ (vs.product cols).length = (q+3)*(q+1)^2 := by
  intro vs
  have hv : vs.length = (q+3)*(q+1) := by
    unfold vs
    rw [Linear.kernel_length,Enumerate.rows_length hI,hl]
    ring
  have hp : (vs.product cols).length = vs.length * cols.length := List.length_product _ _
  exact ⟨hv,by rw [hp,hv,hl,sq,Nat.mul_assoc]⟩

variable [Fintype L] [Fintype F] [DecidableEq K]
  {A : Circle I L U q} {f : L →+* K} {θ : K} {ω : L}

/-- Evaluate the matrix and immediately use its first output in the
common-power algorithm. The second output is only a certificate. -/
noncomputable def solveMatrix (p : Parameters a s q b j) (hA : Polar A)
    (D : Global.Data (part a s q b) q (q-1) (c^2) c)
    (f : L →+* K) (θ : K) (ω : L) (cols : List U)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) : Option ℕ :=
  solve p hA D f θ ω (matrixPair D A idx cols).1 enc idx x y

variable [Fintype K] [CharP I 2] [CharP L 2] [CharP K 2]

theorem solveMatrix_correct (p : Parameters a s q b j) (hA : Polar A)
    (hK : Fintype.card K = q^(2*(q-1)))
    (D : Global.Data (part a s q b) q (q-1) (c^2) c)
    (hθ : θ^(q-1) = f (A.e ((c^2 : Iˣ) : I))) (t : Pair q θ (f ω))
    (cols : List U) (hc : ∀ i, i ∈ cols)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E]
    (hE : Fintype.card E = 2^n) (fE : E →+* K) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solveMatrix p hA D f θ ω cols enc idx (fE x) (fE y)) := by
  let _ : NeZero (part a s q b) := ⟨p.retained.pos.ne'⟩
  obtain ⟨hex,hs⟩ := solve_correct p hA hK D hθ t enc idx hn hE fE
  exact hs _ _ (matrixPair_valid D A idx cols hc hex) x y hx hy

end Matrix

omit [DecidableEq I] [Field I] in
/-- Comparison bound for the entire supplementary prime-power table.
Field powering and modular arithmetic are excluded from this count. -/
theorem smooth_comparisons [DecidableEq K] (p : Parameters a s q b j)
    (A : I → K) (idx : I ≃ Fin ((2^a)^2)) :
    let is := Search.elements idx
    (is.map (fun i => (PrimePower.measuredTable A (small s b) (smooth a s q b)
      p.factors is i).2)).sum ≤ q * ((4*a*b)*(q+(q^2-1))) := by
  intro is
  have hl : is.length = q := by rw [p.hq,p.hs]; exact Search.length_elements idx
  have hs : smooth a s q b < 2^(4*a*b) := (Nat.div_le_self _ _).trans_lt p.bit_size
  have hb (r : ℕ) (hr : r.Prime) (hd : r ∣ smooth a s q b) : r ≤ q^2-1 :=
    Nat.le_of_dvd p.base_pos (p.smooth_prime hr hd)
  have ht := PrimePower.measuredTable_total A (small s b) p.factors hs hb is is
  rw [hl] at ht
  exact ht


section Quotient

variable [Fintype I] [Fintype L] [Fintype F] [CharP I 2] [CharP L 2]

/-- The linear stage as a function of the two small-field presentations.
Even the finite type used by the dot products comes from the explicit
list of points in the quadratic field. -/
def quotientPair (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) :
    (rootsOfUnity (q+1) L → ZMod (part a s q b)) ×
    (rootsOfUnity (q+1) L → ZMod (part a s q b)) :=
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  matrixPair (chooseData p hI idx p.retained.dvd p.retained.const)
    (Enumerate.circle hI idx e) idx (Enumerate.points q coeff)

attribute [local instance] circleList

omit [Fintype L] [CharP I 2] [CharP L 2] in
theorem quotientPair_eq (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) :
    quotientPair p hI e idx coeff =
      matrixPair (chooseData p hI idx p.retained.dvd p.retained.const)
        (Enumerate.circle hI idx e) idx (Enumerate.points q coeff) := by
  unfold quotientPair
  dsimp only
  rw [Subsingleton.elim (Fintype.ofList (Enumerate.points q coeff)
    (Enumerate.mem_points coeff)) (circleList (q := q) (L := L))]


open scoped Classical

/-- In the quotient presentation all matrix inputs and the decoder's
orbit parameters are obtained from the small-field labellings. -/
theorem quotient_solve (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (coeff : L ≃ Fin (q^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hE : Fintype.card E = 2^n) :
    let c := chooseScalar p hI idx
    let z := e ((c^2 : Iˣ) : I)
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL
      (coefficient_order e (chooseScalar_order p hI idx))⟩
    let D := chooseData p hI idx p.retained.dvd p.retained.const
    let cols := Enumerate.points q coeff
    let A := Enumerate.circle hI idx e
    let t := quotientPair p hI e idx coeff
    Nonempty (E →+* AdjoinRoot P) ∧
    cols.length = q+1 ∧ (Enumerate.rows idx cols).length = (q+2)*(q+1) ∧
    D.Valid A t.1 t.2 ∧
    ∀ u : E →+* AdjoinRoot P, ∀ x y : E, x ≠ 0 → y ≠ 0 →
      Correct x y (solve p (Realize.polar hI hL e) D (AdjoinRoot.of P)
        (AdjoinRoot.root P) (chooseOmega q coeff) t.1 enc idx (u x) (u y)) := by
  let _ : NeZero (part a s q b) := ⟨p.retained.pos.ne'⟩
  obtain ⟨he,hex,hsolve⟩ := quotient_solution p hI hL e enc idx coeff hn hE
  have hl := Enumerate.points_length hL coeff
  have hr := Enumerate.rows_length hI idx (Enumerate.points q coeff)
  rw [hl] at hr
  have hv := matrixPair_valid _ _ idx (Enumerate.points q coeff)
    (Enumerate.mem_points coeff) hex
  dsimp only
  rw [quotientPair_eq,Enumerate.circle_eq]
  exact ⟨he,hl,hr,hv,hsolve _ _ hv⟩

end Quotient

end BinaryKummer.Family
