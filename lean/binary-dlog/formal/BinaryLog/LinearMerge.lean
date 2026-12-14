import BinaryLog.LinearKernel
import BinaryLog.Canonical
import Mathlib.Algebra.Field.ZMod

/-!
# Finding a unimodular vector in a generated submodule

At a prime dividing the modulus, a nonzero pairing of the two current
vectors is retained. At every other prime divisor we try the next entry
of the column list. A gcd with a large power implements these simultaneous
choices without factoring the modulus.
-/

namespace BinaryLog.Linear

variable {m p : ℕ} {I : Type*}

/-- The multiplier for a new entry. At prime divisors of the modulus its
nonzero set is exactly the zero set of `d`. -/
def complement (d : ZMod m) : ZMod m :=
  ↑(m / m.gcd (d.val^(m.log2+1)))

theorem complement_zero_iff [NeZero m] [Fact p.Prime] (h : p ∣ m) (d : ZMod m) :
    ZMod.castHom h (ZMod p) (complement d) = 0 ↔ ZMod.castHom h (ZMod p) d ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hc := Canonical.strip_coprime (NeZero.pos m) Nat.lt_log2_self d.val
  rw [complement,map_natCast,ZMod.natCast_eq_zero_iff,ZMod.castHom_apply,ZMod.cast_eq_val,
    ne_eq,ZMod.natCast_eq_zero_iff]
  constructor
  · intro ha hd
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hd : p ∣ 1)
  · intro hd
    have hv : p ∣ m.gcd (d.val^(m.log2+1)) * (m / m.gcd (d.val^(m.log2+1))) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact h
    exact (hp.dvd_mul.mp hv).resolve_left fun hg =>
      hd (hp.dvd_of_dvd_pow (hg.trans (Nat.gcd_dvd_right _ _)))

abbrev State (m : ℕ) (I : Type*) := Column m I × Column m I

variable [DecidableEq I] [Fintype I]

def pairing (t : State m I) := t.2.read ⬝ᵥ t.1.read

/-- Process one coordinate of one column. -/
def merge (cols : List I) (t : State m I) (v : Column m I) (i : I) : State m I :=
  let d := pairing t
  let a := complement d
  (save cols (d • t.1.read + a • v.read),
   save cols (d • t.2.read + a • Pi.single i 1))

variable {cols : List I} {t : State m I} {v : Column m I} {i : I}

private theorem pairing_merge (hc : ∀ i, i ∈ cols) (t : State m I)
    (v : Column m I) (i : I) :
    pairing (merge cols t v i) =
      pairing t * (pairing t * pairing t + complement (pairing t) * t.1.read i) +
      complement (pairing t) * (pairing t * (t.2.read ⬝ᵥ v.read) + complement (pairing t) * v.read i) := by
  simp only [merge,pairing,read_save hc,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_smul,smul_eq_mul,single_dotProduct,one_mul]

theorem merge_zero [NeZero m] [Fact p.Prime] (hc : ∀ i, i ∈ cols) (h : p ∣ m)
    (hz : ZMod.castHom h (ZMod p) (pairing (merge cols t v i)) = 0) :
    ZMod.castHom h (ZMod p) (pairing t) = 0 ∧ ZMod.castHom h (ZMod p) (v.read i) = 0 := by
  rw [pairing_merge hc] at hz
  simp only [map_add,map_mul] at hz
  by_cases he : ZMod.castHom h (ZMod p) (pairing t) = 0
  · have hn := mt (complement_zero_iff h (pairing t)).mp (not_not.mpr he)
    exact ⟨he,by simpa only [he,zero_mul,zero_add,mul_eq_zero,hn,false_or] using hz⟩
  · have ha := (complement_zero_iff h (pairing t)).mpr he
    simp only [ha,zero_mul,add_zero,mul_eq_zero,he,false_or] at hz

/-- Fold over the product of the column list and all coordinate indices. -/
def gather (cols : List I) : List (Column m I × I) → State m I
  | [] => (save cols 0,save cols 0)
  | (v,i)::xs => merge cols (gather cols xs) v i

theorem gather_mem (hc : ∀ i, i ∈ cols) (vs : List (Column m I))
    (xs : List (Column m I × I)) (hsub : ∀ z ∈ xs, z.1 ∈ vs) :
    (gather cols xs).1.read ∈ space vs := by
  induction xs with
  | nil => simpa only [gather,read_save hc] using (space vs).zero_mem
  | cons z xs ih =>
    rcases z with ⟨v,i⟩
    have hv : v ∈ vs := hsub _ (List.mem_cons_self ..)
    have ht := ih (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
    simp only [gather,merge,read_save hc]
    exact (space vs).add_mem ((space vs).smul_mem _ ht)
      ((space vs).smul_mem _ (read_mem hv))

theorem gather_zero [NeZero m] [Fact p.Prime] (hc : ∀ i, i ∈ cols) (h : p ∣ m)
    {xs : List (Column m I × I)}
    (hz : ZMod.castHom h (ZMod p) (pairing (gather cols xs)) = 0) :
    ∀ z ∈ xs, ZMod.castHom h (ZMod p) (z.1.read z.2) = 0 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rcases z with ⟨v,i⟩
    rw [gather] at hz
    obtain ⟨ht,hv⟩ := merge_zero hc h hz
    exact List.forall_mem_cons.mpr ⟨hv,ih ht⟩

theorem pairing_unit [NeZero m] (hc : ∀ i, i ∈ cols) {vs : List (Column m I)}
    (hex : ∃ x w, x ∈ space vs ∧ w ⬝ᵥ x = 1) :
    IsUnit (pairing (gather cols (vs.product cols))) := by
  let d := pairing (gather cols (vs.product cols))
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
  have hv (v : Column m I) (hmem : v ∈ vs) (i : I) : φ (v.read i) = 0 :=
    gather_zero hc h hz (v,i) (List.mem_product.mpr ⟨hmem,hc i⟩)
  obtain ⟨x,w,hx,hw⟩ := hex
  have hzero : ∀ i, φ (x i) = 0 := by
    refine space_induct (P := fun y => ∀ i, φ (y i) = 0) hx hv (by simp) ?_ ?_
    · intro y z hy hz' i
      rw [Pi.add_apply,map_add,hy,hz',zero_add]
    · intro a y hy i
      rw [Pi.smul_apply,smul_eq_mul,map_mul,hy,mul_zero]
  have hsum := congrArg φ hw
  simp only [dotProduct,map_sum,map_mul,hzero,mul_zero,Finset.sum_const_zero,map_one] at hsum
  exact zero_ne_one hsum

end BinaryLog.Linear
