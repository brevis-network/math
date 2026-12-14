import BinarySecant.Shifted
import BinaryTwo.ReportCost

/-!
# A stored power table for removing the common offset

Choose the first enumerated sample. Store its projected base once
and evaluate a single exponentiation at each listed position. The
decoder is called once on the resulting list, irrespective of how
often it reads an entry. Its internal field operations are separate.
-/

namespace BinarySecant.ShiftedCost

open BinaryHermite.Normalize (RecoverSpec)
open BinaryKummer (Projection)
open BinaryLog.Eliminate (Column save)
open BinaryTwo.Fast (power)
open BinaryTwo.ReportCost (Bound products)

variable {K : Type*} [Field K] {N L w : ℕ} {Ω : Finset K} {α β : K}
  {recover : (K → K) → ℕ} {zs : List K} {v : K → ZMod L} {a b : ZMod L}

/-- A power decoder for a nontrivial group needs a nonempty sample. -/
theorem anchor_mem (hN : 1 < N) (hrec : RecoverSpec Ω β N recover)
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) : zs.head?.getD 0 ∈ Ω := by
  cases zs with
  | nil =>
    have he := hrec.separates 0 (by omega) 1 hN 1 1 one_ne_zero one_ne_zero
      (fun z hz => (List.not_mem_nil ((hzs z).mpr hz)).elim)
    omega
  | cons z zs => exact (hzs z).mp (List.mem_cons_self ..)

/-- The exact powers charged by the table construction. -/
def exponents (N : ℕ) (zs : List K) (v : K → ZMod L) : List ℕ :=
  let c := v (zs.head?.getD 0)
  N/L :: zs.map fun z => (v z-c).val

theorem bound (hN : 0 < N) (hd : L ∣ N) (zs : List K) (v : K → ZMod L) :
    Bound (exponents N zs v) (zs.length+1) N := by
  let _ : NeZero L := ⟨(Nat.pos_of_dvd_of_pos hd hN).ne'⟩
  refine ⟨by simp [exponents],?_⟩
  intro j hj
  simp only [exponents,List.mem_cons,List.mem_map] at hj
  rcases hj with rfl|⟨z,_,rfl⟩
  · exact Nat.div_le_self _ _
  · exact (ZMod.val_lt _).le.trans (Nat.le_of_dvd hN hd)

theorem cost (hN : 0 < N) (hd : L ∣ N) (hw : N < 2^w) (zs : List K) (v : K → ZMod L) :
    products (exponents N zs v) ≤ (zs.length+1)*(2*w) :=
  (bound hN hd zs v).products_le hw

/-- For the standard quadratic parameters the extra field products
are quartic in n, independently of whether the table is correct. -/
theorem standard_cost {n a q d : ℕ} (P : BinaryHermite.Square n a q d)
    (hn : 4 ≤ n) (hq : q ≤ 2^14*n^2) (hd : L ∣ q^d-1) (hz : zs.length ≤ q)
    (v : K → ZMod L) :
    products (exponents (q^d-1) zs v) ≤ 2^20*n^4 := by
  have ha : 2*a ≤ 14+2*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [← P.q_power,pow_add,Nat.mul_comm 2 n,pow_mul]
    exact hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have hw : q^d-1 < 2^(2*a*d) := by
    rw [pow_mul,← P.q_power]
    exact Nat.sub_lt (Nat.pow_pos P.q_pos) Nat.one_pos
  have hp : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have h₁ : zs.length+1 ≤ 2^15*n^2 := by omega
  have h₂ : 2*(2*a*d) ≤ 32*n^2 := by
    rw [P.N_eq]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2*n) (by omega : 2*a ≤ 8*n))).trans_eq
      (by ring)
  exact (cost P.full_order_pos hd hw zs v).trans ((Nat.mul_le_mul h₁ h₂).trans_eq (by ring))

/-- The projection exponent and all difference exponents are evaluated
by the explicit binary recursion. -/
def cache (α : K) (N : ℕ) (zs : List K) (v : K → ZMod L) : Column K K :=
  let z₀ := zs.head?.getD 0
  let x := power (α+z₀) (N/L)
  let c := v z₀
  save zs fun z => power x (v z-c).val

theorem cache_length (α : K) (N : ℕ) (zs : List K) (v : K → ZMod L) :
    (cache α N zs v).entries.length = zs.length := List.length_map _

variable [DecidableEq K]

private theorem read_save_at (f : K → K) {z : K} (hz : z ∈ zs) :
    (save zs f).read z = f z := by
  unfold Column.read save
  induction zs with
  | nil => contradiction
  | cons t ts ih =>
    by_cases he : z = t
    · subst t
      simp
    · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr he] using
        ih ((List.mem_cons.mp hz).resolve_left he)

theorem cache_eq (α : K) (N : ℕ) (v : K → ZMod L) {z : K} (hz : z ∈ zs) :
    (cache α N zs v).read z = Shifted.observations α N (zs.head?.getD 0) v z :=
  read_save_at _ hz

def normalizeList (α : K) (recover : (K → K) → ℕ) (N : ℕ) (zs : List K) (v : K → ZMod L) :
    K → ZMod L :=
  let z₀ := zs.head?.getD 0
  let table := cache α N zs v
  let t := recover table.read / (N/L)
  let c := v z₀ - (t : ZMod L)
  fun z => v z-c

variable (W : Projection K N L) (hN : 1 < N) (hd : L ∣ N)
  (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0) (hn : ∀ z ∈ Ω, α+z ≠ 0)
  (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) (hv : ∀ z ∈ Ω, v z = a * W.log (α+z) + b)
include hN hd hrec hα hn hzs hv

theorem recover_cache :
    recover (cache α N zs v).read = recover (Shifted.observations α N (zs.head?.getD 0) v) := by
  let z₀ := zs.head?.getD 0
  have hz₀ : z₀ ∈ Ω := anchor_mem hN hrec hzs
  have hpos : 0 < N := by omega
  have hL := Nat.pos_of_dvd_of_pos hd hpos
  let _ : NeZero L := ⟨hL.ne'⟩
  have hp := Nat.div_pos (Nat.le_of_dvd hpos hd) hL
  let e := N/L * (a*W.log (α+z₀)).val
  have he : e < N := (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp).trans_eq
    (Nat.div_mul_cancel hd)
  rw [Shifted.recover_eq W hpos hd hrec hα hn hz₀ hv]
  apply hrec e he ((α/(α+z₀))^e) (pow_ne_zero _ (div_ne_zero hα (hn z₀ hz₀)))
  intro z hz
  rw [cache_eq _ _ _ ((hzs z).mpr hz)]
  exact Shifted.observation_eq W hα (hn z₀ hz₀) (hv z₀ hz₀) (hn z hz) (hv z hz)

theorem normalizeList_eq : ∀ z ∈ Ω, normalizeList α recover N zs v z = a * W.log (α+z) := by
  intro z hz
  dsimp only [normalizeList]
  rw [recover_cache W hN hd hrec hα hn hzs hv]
  exact Shifted.normalize_eq W (by omega) hd hrec hα hn (anchor_mem hN hrec hzs) hv z hz

end BinarySecant.ShiftedCost
