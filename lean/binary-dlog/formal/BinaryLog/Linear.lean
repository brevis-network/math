import BinaryLog.LinearMerge

/-!
# Linear systems over a positive composite modulus

Both solvers take lists covering the row and column index types. Repetitions
are allowed. The homogeneous solver finds a solution with a dual witness
whenever such a pair exists. The affine solver works for any consistent
right hand side. Neither algorithm uses the factorization of the modulus
or a Smith normal form.

For a row `r`, let `d` be the gcd of the modulus and the current
evaluations `r ⬝ᵥ v`. Extended gcd produces a column combination `u`
with evaluation `d`. Replace each column by `v - ((r ⬝ᵥ v)/d) • u` using
exact division of integer representatives. Also keep `(m/d) • u`. These
columns generate precisely the row kernel inside the previous span.

For the homogeneous problem, maintain a column `x` and a witness `w`.
At each entry `v i` put `D = w ⬝ᵥ x`, `k = m.log2+1`,
`A = m / gcd(m,D.val^k)`. Replace the pair by
`(D • x + A • v, D • w + A • e_i)`. Modulo a prime dividing the modulus,
a nonzero pairing stays nonzero. A zero pairing becomes nonzero whenever
the entry being tested is nonzero. After all entries, the pairing is a
unit if any admissible pair exists. Rescale the witness by its inverse.

For affine equations, homogenize with one extra coordinate and use a
final Bézout combination to set that coordinate to one.
-/

namespace BinaryLog.Linear

variable {m : ℕ} {I J : Type*} [DecidableEq I] [Fintype I]

/-- Produce a candidate null vector and a dual vector certifying that its
entries generate the unit ideal. -/
def solve (R : J → Vec m I) (rows : List J) (cols : List I) : Vec m I × Vec m I :=
  let vs := kernel R cols rows
  let t := gather cols (vs.product cols)
  (t.1.read, (pairing t)⁻¹ • t.2.read)

theorem solve_correct [NeZero m] (R : J → Vec m I) (rows : List J) (cols : List I)
    (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols)
    (hex : ∃ x w, (∀ j, R j ⬝ᵥ x = 0) ∧ w ⬝ᵥ x = 1) :
    (∀ j, R j ⬝ᵥ (solve R rows cols).1 = 0) ∧
      (solve R rows cols).2 ⬝ᵥ (solve R rows cols).1 = 1 := by
  let vs := kernel R cols rows
  let t := gather cols (vs.product cols)
  obtain ⟨x,w,hx,hw⟩ := hex
  have hx' : x ∈ space vs := (kernel_iff R hr hc x).mpr hx
  have hu : IsUnit (pairing t) := pairing_unit hc ⟨x,w,hx',hw⟩
  have ht : t.1.read ∈ space vs := gather_mem hc vs _ (by
    rintro ⟨v,i⟩ h
    exact (List.mem_product.mp h).1)
  refine ⟨(kernel_iff R hr hc _).mp ht,?_⟩
  change ((pairing t)⁻¹ • t.2.read) ⬝ᵥ t.1.read = 1
  rw [smul_dotProduct,smul_eq_mul]
  exact ZMod.inv_mul_of_unit _ hu

/-- Normalize one specified linear functional on the span. -/
def normalize (cols : List I) (r : Vec m I) (vs : List (Column m I)) : Vec m I :=
  let p := pivot cols r vs
  (p.1 : ZMod m)⁻¹ • p.2.read

theorem normalize_correct [NeZero m] {cols : List I} (hc : ∀ i, i ∈ cols)
    (r : Vec m I) (vs : List (Column m I))
    (hex : ∃ x ∈ space vs, r ⬝ᵥ x = 1) :
    normalize cols r vs ∈ space vs ∧ r ⬝ᵥ normalize cols r vs = 1 := by
  obtain ⟨x,hx,he⟩ := hex
  have hp := pivot_spec hc r vs
  obtain ⟨a,ha⟩ := hp.image hc hx
  have hu : IsUnit (a * ((pivot cols r vs).1 : ZMod m)) := by
    rw [← ha,he]
    exact isUnit_one
  refine ⟨(space vs).smul_mem _ hp.mem,?_⟩
  simp only [normalize,dotProduct_smul,smul_eq_mul,hp.value]
  exact ZMod.inv_mul_of_unit _ (IsUnit.mul_iff.mp hu).2

/-- Adjoin a homogeneous coordinate indexed by `none`. -/
def augment (R : J → Vec m I) (b : J → ZMod m) (j : J) : Vec m (Option I)
  | none => -b j
  | some i => R j i

omit [DecidableEq I] in
theorem augment_dot (R : J → Vec m I) (b : J → ZMod m) (j : J) (x : Vec m (Option I)) :
    augment R b j ⬝ᵥ x = -b j * x none + R j ⬝ᵥ (fun i => x (some i)) := by
  rw [dotProduct,Fintype.sum_option]
  rfl

/-- Solve the augmented system while fixing the extra coordinate to one. -/
def solveAffine (R : J → Vec m I) (b : J → ZMod m)
    (rows : List J) (cols : List I) : Vec m I :=
  let cs := none :: cols.map some
  let y := normalize cs (Pi.single none 1) (kernel (augment R b) cs rows)
  fun i => y (some i)

theorem solveAffine_correct [NeZero m] (R : J → Vec m I) (b : J → ZMod m)
    (rows : List J) (cols : List I) (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols)
    (hex : ∃ x, ∀ j, R j ⬝ᵥ x = b j) :
    ∀ j, R j ⬝ᵥ solveAffine R b rows cols = b j := by
  let cs := none :: cols.map some
  have hcs : ∀ i, i ∈ cs := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)
  let vs := kernel (augment R b) cs rows
  let r : Vec m (Option I) := Pi.single none 1
  have hr' (x : Vec m (Option I)) : r ⬝ᵥ x = x none := by
    rw [show r = Pi.single none 1 from rfl,single_dotProduct,one_mul]
  obtain ⟨x,hx⟩ := hex
  let z : Vec m (Option I) := fun i => i.elim 1 x
  have hz : z ∈ space vs := by
    apply (kernel_iff _ hr hcs _).mpr
    intro j
    rw [augment_dot]
    change -b j * 1 + R j ⬝ᵥ x = 0
    rw [hx,mul_one,neg_add_cancel]
  obtain ⟨hy,hn⟩ := normalize_correct hcs r vs ⟨z,hz,(hr' z).trans rfl⟩
  rw [hr'] at hn
  intro j
  have h := (kernel_iff _ hr hcs _).mp hy j
  rw [augment_dot,hn,mul_one,neg_add_eq_zero] at h
  exact h.symm

end BinaryLog.Linear
