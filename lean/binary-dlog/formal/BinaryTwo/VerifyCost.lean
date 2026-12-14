import BinaryTwo.ReportCost

/-!
# Checking a logarithm table with bounded binary powers

Reduce each Bézout coefficient modulo L before field exponentiation.
This is valid for all input tables, since the projected field elements
have period dividing L. The resulting verification includes a table
of the projected bases, a single Bézout scan and all sample checks.
-/

namespace BinaryTwo.VerifyCost

open BinaryHermite BinaryLog.Eliminate BinaryTwo.Fast BinaryTwo.ReportCost
open BinaryHermite.Scalars (indices indices_cover indices_length)
open BinaryHermite.Square (remaining smooth)

variable {K I E : Type*} [Field K] {L n a q d : ℕ}

theorem reduced_power (hL : 0 < L) {x : K} (hx : x^L=1) (v : ℤ) :
    power x (v : ZMod L).val = x^v := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have hn := BinaryLog.PrimePower.period_nonzero hL hx
  rw [power_eq,← zpow_natCast,ZMod.val_intCast]
  conv_rhs =>
    rw [← Int.emod_add_mul_ediv v (L:ℤ),zpow_add₀ hn,zpow_mul,zpow_natCast,hx,one_zpow,mul_one]

/-- Input elements need only have period dividing L. The list records
two powers per step. There is also one ordinary product per step. -/
def bezout (L : ℕ) (A : I → K) (t : I → ℕ) : List I → (ℕ × K) × List ℕ
  | [] => ((L,1),[])
  | i :: is =>
    let z := bezout L A t is
    let u := (z.1.1.gcdA (t i) : ZMod L).val
    let v := (z.1.1.gcdB (t i) : ZMod L).val
    ((z.1.1.gcd (t i),power z.1.2 u * power (A i) v),u :: v :: z.2)

theorem bezout_spec (hL : 0 < L) (A : I → K) (ha : ∀ i, A i ^ L = 1) (t : I → ℕ)
    (is : List I) :
    (bezout L A t is).1 = BinaryHecke.Normalize.bezout L A t is ∧
      (bezout L A t is).1.2 ^ L = 1 := by
  induction is with
  | nil => simp [bezout,BinaryHecke.Normalize.bezout]
  | cons i is ih =>
    constructor
    · simp only [bezout,BinaryHecke.Normalize.bezout,reduced_power hL ih.2,
        reduced_power hL (ha i)]
      rw [ih.1]
    · simp only [bezout,power_eq,mul_pow]
      rw [pow_right_comm,ih.2,pow_right_comm (A i),ha,one_pow,one_pow,one_mul]

theorem bezout_bound (hL : 0 < L) (A : I → K) (t : I → ℕ) (is : List I) :
    Bound (bezout L A t is).2 (2*is.length) L := by
  let _ : NeZero L := ⟨hL.ne'⟩
  induction is with
  | nil => simp [bezout,Bound.mk]
  | cons i is ih =>
    refine ⟨?_,?_⟩
    · have := ih.size
      simp only [bezout,List.length_cons]
      omega
    · intro j hj
      simp only [bezout,List.mem_cons] at hj
      rcases hj with rfl|rfl|hj
      · exact (ZMod.val_lt _).le
      · exact (ZMod.val_lt _).le
      · exact ih.width j hj

variable [DecidableEq K]

/-- The exponent used to form each base is (q^d-1)/L. Save each
projected element once for the reconstruction and checking passes. -/
def check (L B : ℕ) (A : I → K) (t : I → ℕ) [DecidableEq I] (is : List I) :
    Bool × List ℕ :=
  let col := save is (fun i => power (A i) B)
  let z := bezout L col.read t is
  let g := z.1.2
  let test := decide (power g L = 1) && is.all (fun i => decide (power g (t i) = col.read i))
  (test,L :: (is.map (fun _ => B) ++ z.2 ++ is.map t))

theorem check_eq [DecidableEq I] {S C B : ℕ}
    (hL : 0 < L) (hB : B = C*S) (A : I → K) (ha : ∀ i, A i ^ (B*L) = 1)
    (t : I → ℕ) (is : List I) (hc : ∀ i, i ∈ is) :
    (check L B A t is).1 =
      BinaryHecke.Normalize.checkLarge (fun i => A i ^ C) S L is t := by
  have hp (i : I) : (A i ^ B)^L=1 := by rw [← pow_mul,ha]
  have he := (bezout_spec hL _ hp t is).1
  simp only [check,read_save hc,power_eq,he,BinaryHecke.Normalize.checkLarge,
    BinaryHecke.Normalize.recoverBase]
  simp only [hB,pow_mul]
  rfl

theorem check_bound [DecidableEq I] {B M : ℕ} (hL : 0 < L) (h₁ : L ≤ M) (h₂ : B ≤ M)
    (A : I → K) (t : I → ℕ) (ht : ∀ i, t i < L) (is : List I) :
    Bound (check L B A t is).2 (1+4*is.length) M := by
  have h := bezout_bound hL (save is (fun i => power (A i) B)).read t is
  refine ⟨?_,?_⟩
  · have hh := h.size
    simp only [check,List.length_cons,List.length_append,List.length_map]
    omega
  · intro j hj
    simp only [check,List.mem_cons,List.mem_append,List.mem_map] at hj
    rcases hj with rfl|((⟨i,_,rfl⟩|hj)|⟨i,_,rfl⟩)
    · exact h₁
    · exact h₂
    · exact (h.width j hj).trans h₁
    · exact (ht i).le.trans h₁

def verify (_P : Square n a q d) (Ω : Finset K) (α : K)
    (sample : K → E) (log : E → ZMod (remaining n q)) (zs : List K) : Bool × List ℕ :=
  check (remaining n q) ((q^d-1)/remaining n q) (fun i : Ω => α+i.val)
    (Normalize.large Ω sample log) (indices Ω zs)

theorem verify_eq [Fintype K] (P : Square n a q d) (Ω : Finset K) (α : K)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K=q^d)
    (sample : K → E) (log : E → ZMod (remaining n q)) (zs : List K)
    (hc : ∀ z ∈ Ω, z ∈ zs) :
    (verify P Ω α sample log zs).1 = P.verify Ω α sample log zs := by
  apply check_eq P.remaining_pos P.projection_power _ _ _ _ (indices_cover hc)
  intro i
  rw [Nat.div_mul_cancel P.full_order_dvd,← hK]
  exact FiniteField.pow_card_sub_one_eq_one _ (hn i i.property)

/-- The additional summand counts one Bézout multiplication per entry.
No validity condition on the sample or table is used in the bound. -/
theorem verify_cost (P : Square n a q d) (Ω : Finset K) (α : K)
    (sample : K → E) (log : E → ZMod (remaining n q)) (zs : List K) (hz : zs.length ≤ q) :
    products (verify P Ω α sample log zs).2 + (indices Ω zs).length ≤
      (1+4*q)*(2*(2*a*d)) + q := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  have hL := Nat.le_of_dvd P.full_order_pos P.full_order_dvd
  have ht (i : Ω) : Normalize.large Ω sample log i < remaining n q := ZMod.val_lt _
  have h := check_bound P.remaining_pos hL (Nat.div_le_self _ (remaining n q))
    (fun i : Ω => α+i.val) _ ht (indices Ω zs)
  have hM : q^d-1 < 2^(2*a*d) := by
    rw [pow_mul,← P.q_power]
    exact Nat.sub_lt (Nat.pow_pos P.q_pos) Nat.one_pos
  have hs := (indices_length Ω zs).trans hz
  exact Nat.add_le_add ((h.products_le hM).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) 1))) hs

theorem overall (P : Square n a q d) (hn : 4 ≤ n) (hq : q ≤ 2^14*n^2) :
    (1+4*q)*(2*(2*a*d)) + q + 2^18*n^4 ≤ 2^22*n^4 := by
  have ha : 2*a ≤ 14+2*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [← P.q_power,pow_add,Nat.mul_comm 2 n,pow_mul]
    exact hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have h₁ : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 2*(2*a*d) ≤ 24*n^2 := by
    rw [P.N_eq]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2*n) (by omega : 2*a ≤ 6*n))).trans_eq
      (by ring)
  have h₄ : (1+4*q)*(2*(2*a*d)) ≤ 2^17*24*n^4 := by
    rw [show 2^17*24*n^4 = (2^17*n^2)*(24*n^2) by ring]
    exact Nat.mul_le_mul (by omega) h₃
  omega

open BinaryHermite.Family (positions units units_spec points points_cover points_length shift_ne)

variable {J : Type*} [AddCommGroup E] [Field I] [DecidableEq I] [Field J]
  (B : PointDecoder d q K) (P : Square n a q d) (D : BinaryHecke.Elliptic.Data q d E K)
  (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K) (idx : I ≃ Fin q)
  (labels : J ≃ Fin (q^2)) (log : E → ZMod (remaining n q)) (x y : K)

/-- Include verification before the two-target computation. The charge
counts products from binary powers and Bézout steps. It excludes sample
selection, table generation, decoder calls and integer arithmetic. -/
def report : Option Report × ℕ :=
  let Ω := positions q (units e idx) A c
  let zs := points e idx A c
  let sample := Samples.sample A c mk ι labels
  let v := verify P Ω D.alpha sample log zs
  let cost := products v.2 + (indices Ω zs).length
  if v.1 then
    let t := Normalize.large Ω sample log
    let r := pair P Ω zs (B.decode zs D.alpha⁻¹) t x y
    (some r.1,cost+products r.2)
  else (none,cost)

theorem report_eq [Fintype K] [CharP K 2] (hK : Fintype.card K=q^d) :
    (report B P D A c mk e ι idx labels log x y).1 =
      B.report P D A c mk e ι idx labels log x y := by
  have hc := points_cover e idx A c
  have he := verify_eq P _ _ (shift_ne D (units_spec e idx) A c)
    hK (Samples.sample A c mk ι labels) log _ hc
  change _ = PointDecoder.accepts P D A c mk e ι idx labels log at he
  dsimp only [report,PointDecoder.report]
  split
  next h =>
    rw [if_pos (he.symm.trans h)]
    exact congrArg some (pair_eq P _ _ hc _ _ _ _)
  next h => rw [if_neg (fun ht => h (he.trans ht))]

theorem report_cost (hn : 4 ≤ n) (hq : q ≤ 2^14*n^2) :
    (report B P D A c mk e ι idx labels log x y).2 ≤ 2^22*n^4 := by
  let Ω := positions q (units e idx) A c
  let zs := points e idx A c
  let sample := Samples.sample A c mk ι labels
  have hz := points_length e idx A c
  have hv := verify_cost P Ω D.alpha sample log zs hz
  have ht := (pair_standard hn P hq Ω zs (points_cover e idx A c) hz
    (B.decode zs D.alpha⁻¹) sample log x y).2
  dsimp only [report]
  split
  · exact (Nat.add_le_add hv ht).trans (overall P hn hq)
  · exact (hv.trans (Nat.le_add_right _ _)).trans (overall P hn hq)

end BinaryTwo.VerifyCost
