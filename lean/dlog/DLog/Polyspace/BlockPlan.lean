import DLog.Polyspace.BlockSupply
import DLog.Polyspace.BlockReduction

/-!
# A canonical finite prefix algorithm for general finite fields

Select a common integer shift and admissible roots by bounded scans.
Group the primes in increasing order and form each block with rational
LLL. The resulting plan is independent of every analytic estimate.
The main theorem asks only for a uniformly accurate approximation on
valid positive-frequency rectangles. A direct reference estimator gives
a separate correctness test with no accuracy hypothesis.

These definitions specify finite calculations extensionally. Streaming,
bit costs and the polynomial space bound are addressed in the paper.
-/


namespace PrefixBlocks
open Polynomial Finset
open scoped Classical
noncomputable section
variable {p m : ℕ} {I : Input p m}

/-! ## Finite search and canonical assembly of a block plan

These definitions specify the lists by finite sets and increasing order.
Regenerating the same lists by rescanning is part of the paper's separate
bit and space analysis. Each block takes exactly localBits primes.
-/

namespace Input

variable (I : Input p m)

/-- All tested roots are canonical representatives. -/
def roots (r : ℕ) : Finset ℕ :=
  (range r).filter fun z => I.usableRoot I.F (z : ZMod r)

/-- The prime pool after the chosen shift. -/
def pool (R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun r => Odd r ∧ r ≠ p ∧ (I.roots r).Nonempty

def shifts : Finset ℕ :=
  (range I.limit).filter fun b => I.quota ≤ ((I.shift b).pool I.limit).card

/-- The least shift with enough primes. -/
def selected := DLog.Auxiliary.firstIndex I.shifts

theorem selected_spec [Fact p.Prime] :
    I.selected < I.limit ∧ I.quota ≤ ((I.shift I.selected).pool I.limit).card := by
  obtain ⟨b,hb,S,hS,hs⟩ := I.supply I.quota
  have hsub : S ⊆ (I.shift b).pool I.limit := by
    intro r hr
    obtain ⟨hp,ho,hn,hle,huse⟩ := hs r hr
    obtain ⟨t,ht⟩ := (I.usable_shift b r).mpr huse
    let _ : NeZero r := NeZero.of_pos hp.pos
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,ho,hn,?_⟩
    exact ⟨t.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),by
      rw [ZMod.natCast_zmod_val]; exact ht⟩⟩
  have hne : I.shifts.Nonempty :=
    ⟨b, mem_filter.mpr ⟨mem_range.mpr hb, hS.trans (card_le_card hsub)⟩⟩
  have h := mem_filter.mp (DLog.Auxiliary.firstIndex_mem hne)
  exact ⟨mem_range.mp h.1,h.2⟩

end Input

/-- A stock of auxiliary primes that covers the two numerical thresholds. -/
structure Stock (I : Input p m) where
  cap : ℕ
  enough : I.totalBits + I.localBits ≤ (I.pool cap).card

namespace Stock

variable (S : Stock I)

def primes := I.pool S.cap

theorem properties {r : ℕ} (hr : r ∈ S.primes) :
    r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ S.cap ∧ (I.roots r).Nonempty := by
  obtain ⟨hr',ho,hn,he⟩ := mem_filter.mp hr
  exact ⟨Nat.prime_of_mem_primesLE hr',ho,hn,Nat.le_of_mem_primesLE hr',he⟩

/-- Least admissible point at each prime. -/
def point (I : Input p m) (r : ℕ) : ZMod r := DLog.Auxiliary.firstIndex (I.roots r)

theorem point_spec {r : ℕ} (hr : r ∈ S.primes) : I.usableRoot I.F (point I r) :=
  (mem_filter.mp (DLog.Auxiliary.firstIndex_mem (S.properties hr).2.2.2.2)).2

def groups (I : Input p m) := I.totalBits / I.localBits + 1

theorem group_bounds (I : Input p m) :
    I.totalBits ≤ groups I * I.localBits ∧ groups I * I.localBits ≤ I.totalBits + I.localBits := by
  rw [groups, add_mul, one_mul, mul_comm (I.totalBits/I.localBits)]
  have h₁ := Nat.div_add_mod I.totalBits I.localBits
  have h₂ := Nat.mod_lt I.totalBits I.localBits_pos
  omega

def position (z : Fin (groups I) × Fin I.localBits) : ℕ :=
  S.primes.orderEmbOfFin rfl
    (Fin.castLE ((group_bounds I).2.trans S.enough) (finProdFinEquiv z))

theorem position_mem (z : Fin (groups I) × Fin I.localBits) : S.position z ∈ S.primes :=
  orderEmbOfFin_mem _ _ _

theorem injective : Function.Injective S.position := by
  intro z w he
  exact finProdFinEquiv.injective
    (Fin.castLE_injective _ ((S.primes.orderEmbOfFin rfl).injective he))

def batch (i : Fin (groups I)) := univ.image fun j : Fin I.localBits => S.position (i,j)

def retained := univ.image S.position

theorem retained_subset : S.retained ⊆ S.primes := by
  intro r hr
  obtain ⟨z,_,rfl⟩ := mem_image.mp hr
  exact S.position_mem z

theorem batch_subset (i : Fin (groups I)) : S.batch i ⊆ S.primes := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  exact S.position_mem (i,j)

theorem batch_injective (i : Fin (groups I)) :
    Function.Injective (fun j : Fin I.localBits => S.position (i,j)) :=
  fun _ _ he => (Prod.mk.inj (S.injective he)).2

theorem batch_card (i : Fin (groups I)) : (S.batch i).card = I.localBits := by
  rw [batch, card_image_of_injective _ (S.batch_injective i), card_fin]

theorem retained_card : S.retained.card = groups I * I.localBits := by
  rw [retained, card_image_of_injective _ S.injective, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- The product and the CRT combination are both local to this block. -/
def modulus (i : Fin (groups I)) := ∏ r ∈ S.batch i, r

theorem modulus_lower (i : Fin (groups I)) : 2^I.localBits ≤ S.modulus i := by
  rw [← S.batch_card i]
  exact pow_card_le_prod _ _ _ fun r hr => (S.properties (S.batch_subset i hr)).1.two_le

theorem modulus_upper (i : Fin (groups I)) : S.modulus i ≤ S.cap^I.localBits := by
  rw [← S.batch_card i]
  exact prod_le_pow_card _ _ _ fun r hr => (S.properties (S.batch_subset i hr)).2.2.2.1

theorem coprime [Fact p.Prime] (i : Fin (groups I)) : ¬p ∣ S.modulus i := by
  have hp := (Fact.out : p.Prime)
  rw [← hp.coprime_iff_not_dvd]
  refine Nat.Coprime.prod_right fun r hr => ?_
  have hprime := S.properties (S.batch_subset i hr)
  exact (Nat.coprime_primes hp hprime.1).mpr (Ne.symm hprime.2.2.1)

private theorem positive (i : Fin (groups I)) (r : ℕ) (hr : r ∈ S.batch i) : r ≠ 0 :=
  (S.properties (S.batch_subset i hr)).1.ne_zero

private theorem pairwise (i : Fin (groups I)) :
    Set.Pairwise (S.batch i : Set ℕ) (Function.onFun Nat.Coprime id) :=
  fun _ ha _ hb hab => (Nat.coprime_primes
    (S.properties (S.batch_subset i ha)).1 (S.properties (S.batch_subset i hb)).1).mpr hab

def combined (i : Fin (groups I)) :=
  Nat.chineseRemainderOfFinset (fun r => (point I r).val) id (S.batch i) (S.positive i) (S.pairwise i)

theorem combined_lt (i : Fin (groups I)) : (S.combined i).val < S.modulus i :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ _ _

theorem combined_eq (i : Fin (groups I)) {r : ℕ} (hr : r ∈ S.batch i) :
    ((S.combined i).val : ZMod r) = point I r := by
  let _ : NeZero r := ⟨S.positive i r hr⟩
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((S.combined i).property r hr)]
  exact ZMod.natCast_zmod_val _

/-- The actual reduction of the power-basis multiplier lattice. -/
def block (i : Fin (groups I)) : Blocks.Lattice.ReducedBlock I.F m :=
  BasisReduction.block I.monic I.degree_eq I.hm
    ((show 0 < 2^I.localBits by positivity).trans_le (S.modulus_lower i))
    (S.combined i).val

theorem product : (∏ i, (S.block i).modulus) = ∏ r ∈ S.retained, r := by
  rw [retained, prod_image S.injective.injOn, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  change S.modulus i = _
  rw [modulus, batch, prod_image (S.batch_injective i).injOn]

theorem compatible (r : ℕ) (hr : r ∈ S.retained) :
    ∃ i, r ∣ (S.block i).modulus ∧ ((S.block i).root : ZMod r) = point I r := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hr
  have hm : S.position (i,j) ∈ S.batch i := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  exact ⟨i, dvd_prod_of_mem (fun k => k) hm,
    (Int.cast_natCast _).trans (S.combined_eq i hm)⟩

theorem total_size : 2^I.totalBits ≤ ∏ r ∈ S.retained, r := by
  have he := (group_bounds I).1.trans_eq S.retained_card.symm
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
  exact pow_card_le_prod _ _ _ fun r hr => (S.properties (S.retained_subset hr)).1.two_le

/-- The same preparation works independently of the queried prefix. -/
def plan [Fact p.Prime] : Plan I where
  n := groups I
  block := S.block
  coprime := S.coprime
  local_size := S.modulus_lower
  primes := S.retained.sort (· ≤ ·)
  nodup := sort_nodup _ _
  prime := fun _ hr => (S.properties (S.retained_subset (by simpa using hr))).1
  product := by rw [sort_toFinset]; exact S.product
  total_size := by rw [sort_toFinset]; exact S.total_size
  point := point I
  root := fun _ hr => (S.point_spec (S.retained_subset (by simpa using hr))).2
  compatible := fun _ hr => S.compatible _ (by simpa using hr)

theorem usable [Fact p.Prime] : S.plan.Usable := by
  intro r hr
  have hmem : r ∈ S.retained := by simpa [plan] using hr
  exact (S.point_spec (S.retained_subset hmem)).1

end Stock

namespace Input

variable (I : Input p m)

theorem count_shift (b u : ℕ) : (I.shift b).count u = I.count u :=
  congrArg Finset.card (Finset.filter_congr fun i _ => I.hit_shift b i)

variable [Fact p.Prime]

def stock : Stock (I.shift I.selected) :=
  ⟨I.limit, (I.quota_sufficient I.selected_spec.1).trans I.selected_spec.2⟩

/-- A plan obtained from the supplied problem by finite searches and
local lattice reductions, independently of any frequency estimates. -/
def prepared : Plan (I.shift I.selected) := I.stock.plan

theorem prepared_usable : I.prepared.Usable := I.stock.usable

theorem prepared_bounds :
    I.selected < I.limit ∧
    (∀ r ∈ I.prepared.primes, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ I.limit) ∧
    (∀ i, (I.prepared.block i).modulus ≤ I.limit^(I.shift I.selected).localBits) := by
  refine ⟨I.selected_spec.1, ?_, I.stock.modulus_upper⟩
  intro r hr
  have ht : r ∈ I.stock.retained := by simpa [prepared, Stock.plan] using hr
  obtain ⟨hp,ho,hn,hle,_⟩ := I.stock.properties (I.stock.retained_subset ht)
  exact ⟨hp,ho,hn,hle⟩

/-- A query on the original input after canonical precomputation. -/
def prefixQuery (S : Task I.d → ℚ × ℚ) (u : ℕ) := query I.prepared S u

theorem prefixQuery_correct (fit : I.Fits) {S : Task I.d → ℚ × ℚ}
    (hs : ∀ T : Task I.d, T.Valid → T.Close (S T)) {u : ℕ} (hu : u < p^m) :
    I.prefixQuery S u = I.count u := by
  refine (prefix_correct I.prepared I.prepared_usable hu ?_).trans (I.count_shift I.selected u)
  exact fun r hr k hk t _ => hs _ (I.prepared.task_valid fit hu hr hk t)

/-- Count and bisect after canonical precomputation. -/
def algorithm (S : Task I.d → ℚ × ℚ) : Option ℕ := solve I.prepared S

/-- Direct finite verification, including the shift, roots and local bases.
The reference estimator enumerates the points of every box. -/
theorem reference_all : I.Correct (I.algorithm reference) :=
  (I.correct_shift I.selected _).mp (reference_correct I.prepared I.prepared_usable)

/-- Only the positive-frequency estimates are external hypotheses. No
assumptions on auxiliary primes, reduced bases, or the order of the
input element are needed. The theorem asserts correctness. -/
theorem main (fit : I.Fits) {S : Task I.d → ℚ × ℚ}
    (hs : ∀ T : Task I.d, T.Valid → T.Close (S T)) :
    match I.algorithm S with
    | none => ∀ i : ℕ, (I.project I.g)^i ≠ I.project I.h
    | some i => i < p^m-1 ∧ IsLeast {j : ℕ | (I.project I.g)^j = I.project I.h} i := by
  have h : I.Correct (I.algorithm S) :=
    (I.correct_shift I.selected _).mp (solve_from_boxes I.prepared I.prepared_usable fit hs)
  cases he : I.algorithm S <;> rw [he] at h <;> exact h

end Input

end
end PrefixBlocks
