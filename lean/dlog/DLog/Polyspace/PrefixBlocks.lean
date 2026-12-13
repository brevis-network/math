import DLog.Polyspace.Extension
import DLog.Polyspace.Blocks
import DLog.AuxStream
import DLog.DigitBoxes

/-!
# Prefix recovery in every finite field from local Fourier estimates

The digit expansion is applied to both exponent variables. We derive the
scalar filter identity and its height bound, then compose per-box Fourier
rounding with block multipliers, signed streaming CRT and bisection.

The input includes the defining polynomial after the common shift. It
also includes representatives of the base, target and inverse target.
The correctness theorem takes reduced-basis certificates, root samples
and explicit local approximation bounds. Its hypotheses do not include
the true prefix counts or coefficients of the reconstructed product.

Construction of the certificates, the continuous quadrature estimates
and the bit and space bounds are outside this file.
-/

namespace PrefixBlocks

open Polynomial Finset LiftedFilter
open DLog.DigitBoxes
open scoped Classical

noncomputable section

variable {p m : ℕ}

/-- The data of an instance, with the same radix on both exponent axes.
The coefficient polynomial A includes any shift by a multiple of p^m.
The auxiliary representative t must invert h after reduction. -/
structure Input (p m : ℕ) where
  hm : 0 < m
  F : ℤ[X]
  A : ℤ[X]
  defining : F = X^m - A
  nonnegative : Height.Pos A
  degree : A.natDegree < m
  irreducible : Irreducible (F.map (Int.castRingHom (ZMod p)))
  B : ℕ
  d : ℕ
  radix : 0 < B
  cover : p^m ≤ B^d
  g : AdjoinRoot (F.map (Int.castRingHom (ZMod (p^m))))
  h : AdjoinRoot (F.map (Int.castRingHom (ZMod (p^m))))
  t : AdjoinRoot (F.map (Int.castRingHom (ZMod (p^m))))
  base : Concrete.reduce hm _ g ≠ 0
  inverse : Concrete.reduce hm _ t * Concrete.reduce hm _ h = 1

namespace Input

variable (I : Input p m)

abbrev lifted := I.F.map (Int.castRingHom (ZMod (p^m)))

abbrev project := Concrete.reduce I.hm I.lifted

abbrev residue := I.lifted.map (Concrete.lower p I.hm)

theorem monic : I.F.Monic := by
  rw [I.defining]
  exact monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr I.degree))

theorem degree_eq : I.F.natDegree = m := by
  rw [I.defining, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact I.degree),
    natDegree_X_pow]

theorem residue_irreducible : Irreducible I.residue := by
  have he : (Concrete.lower p I.hm).comp (Int.castRingHom (ZMod (p^m))) =
      Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  rw [residue, lifted, Polynomial.map_map, he]
  exact I.irreducible

/-- Reference prefix count. The endpoint u is excluded. -/
def count (u : ℕ) := ((range u).filter fun i => (I.project I.g)^i = I.project I.h).card

theorem count_le (u : ℕ) : I.count u ≤ u :=
  (card_filter_le _ _).trans_eq (card_range u)

theorem count_pos (u : ℕ) : 0 < I.count u ↔ ∃ i < u, (I.project I.g)^i = I.project I.h := by
  simp [count, card_pos, Finset.Nonempty]

/-- The integer polynomial representing the lifted double sum. -/
def digitSum (u : ℕ) : ℤ[X] :=
  Digits.evaluate (I.monic.map (Int.castRingHom (ZMod (p^m)))) (range u)
    (vec I.d I.B) (fun a => I.g^(I.B^a.val)) I.t I.B I.d

/-- The radix and degree prescription for the initial coefficient bound. -/
def growth := max 1 (I.A.eval 1).toNat

def exponent := (I.d*I.d*I.B + I.d)*I.B

def height := Height.budget m (p^m) I.growth I.exponent

theorem growth_pos : 1 ≤ I.growth := le_max_left _ _

theorem growth_ge : I.A.eval 1 ≤ (I.growth : ℤ) :=
  (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (le_max_right _ _))

theorem mass_eq {V : ℤ[X]} (h : Height.Pos V) : Blocks.Height.mass V = V.eval 1 := by
  rw [Blocks.Height.mass, eval_eq_sum, Polynomial.sum_def]
  exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, abs_of_nonneg (h i)]

variable [Fact p.Prime]

include I in
theorem size_gt_one : 1 < p^m := one_lt_pow₀ (Fact.out : p.Prime).one_lt I.hm.ne'

theorem lifted_degree : I.lifted.natDegree = m := by
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  exact (I.monic.natDegree_map _).trans I.degree_eq

/-- The reduction is a finite field with p^m elements. In particular the
base has period dividing p^m - 1, even if it does not generate the group. -/
theorem period : (I.project I.g)^(p^m-1) = 1 := by
  let _ : Fact (Irreducible I.residue) := ⟨I.residue_irreducible⟩
  have hm : I.lifted.Monic := I.monic.map _
  let e := (AdjoinRoot.powerBasisAux' (hm.map (Concrete.lower p I.hm))).equivFun.toEquiv
  let _ : Fintype (AdjoinRoot I.residue) := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot I.residue) = p^m := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      hm.natDegree_map, I.lifted_degree]
  have hp : (I.project I.g)^(Fintype.card (AdjoinRoot I.residue)-1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one _ I.base
  rwa [hc] at hp

/-- This identity is in the full lifted ring, prior to reading a coordinate. -/
theorem filter_identity {u : ℕ} (hu : u < p^m) :
    AdjoinRoot.mk I.lifted ((I.digitSum u).map (Int.castRingHom (ZMod (p^m)))) =
      AdjoinRoot.of I.lifted (-(I.count u : ZMod (p^m))) := by
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  let _ : Fact (Irreducible I.residue) := ⟨I.residue_irreducible⟩
  let a := fun i : Fin I.d => I.g^(I.B^i.val)
  let x := fun i => Digits.ratio a I.t (vec I.d I.B i)
  let hit := fun i : ℕ => (I.project I.g)^i = I.project I.h
  have hx (i : ℕ) (hi : i < p^m) : I.project (x i) = (I.project I.g)^i * I.project I.t := by
    have hd : ∑ j : Fin I.d, I.B^j.val * vec I.d I.B i j = i := by
      change ∑ j : Fin I.d, I.B^j.val * Digits.digit I.B i j.val = i
      rw [Fin.sum_univ_eq_sum_range (fun j => I.B^j * Digits.digit I.B i j),
        Digits.expansion, Nat.mod_eq_of_lt (hi.trans_le I.cover)]
    simp only [x, a, Digits.ratio, ← pow_mul, prod_pow_eq_pow_sum, hd,
      _root_.map_mul, map_pow, mul_comm]
  have ok (i : ℕ) (hi : i ∈ range u) : I.project (x i) ≠ 0 := by
    rw [hx i ((mem_range.mp hi).trans hu)]
    exact mul_ne_zero (pow_ne_zero _ I.base) (left_ne_zero_of_mul_eq_one I.inverse)
  have spec (i : ℕ) (hi : i ∈ range u) : hit i ↔ I.project (x i) = 1 := by
    rw [hx i ((mem_range.mp hi).trans hu)]
    unfold hit
    constructor
    · intro h
      rw [h, mul_comm]
      exact I.inverse
    · intro h
      simpa only [mul_assoc, show I.project I.t * I.project I.h = 1 from I.inverse,
        mul_one, one_mul] using congrArg (· * I.project I.h) h
  have h := Concrete.actual_sum I.hm (I.monic.map _) I.lifted_degree I.residue_irreducible
    (range u) x ok (fun i => I.project (x i) = 1) (fun _ => Iff.rfl)
  have hc : ((range u).filter fun i => I.project (x i) = 1).card = I.count u :=
    congrArg Finset.card (Finset.filter_congr fun i hi => (spec i hi).symm)
  rw [hc] at h
  change Digits.read I.lifted (I.digitSum u) = _
  rw [digitSum, Digits.evaluate_eq _ _ _ _ _ I.cover, _root_.map_neg, map_natCast]
  exact neg_eq_iff_eq_neg.mp h

/-- A signed mass bound for the exact prefix digit polynomial. -/
theorem height_bound {u : ℕ} (hu : u < p^m) :
    Blocks.Height.mass (I.digitSum u %ₘ I.F) ≤ 2^I.height := by
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  have h : Height.Pos (I.digitSum u %ₘ (X^m - I.A)) ∧
      (I.digitSum u %ₘ (X^m - I.A)).eval 1 ≤ 2^(I.height-1) :=
    Height.vector_bits (I.monic.map _) I.nonnegative I.degree I.growth_pos I.growth_ge
      I.lifted_degree I.radix (range u) (by simpa using hu) (vec I.d I.B)
      (fun _ _ _ => (Nat.mod_lt _ I.radix).le) (fun a => I.g^(I.B^a.val)) I.t I.d
  rw [← I.defining] at h
  rw [mass_eq h.1]
  exact h.2.trans (pow_le_pow_right₀ (by decide) (Nat.sub_le _ _))

end Input

/-! ## Recovering a count from scalar evaluations -/

/-- Local data for a fixed choice of shift and blocks. This same plan
can be used for all prefixes. A block certificate contains a unimodular
row operation and rational Gram--Schmidt data, as in Blocks.lean. -/
structure Plan (I : Input p m) where
  n : ℕ
  block : Fin n → Blocks.Lattice.ReducedBlock I.F m
  coprime : ∀ i, ¬p ∣ (block i).modulus
  local_size : ∀ i, 2^((m + Nat.clog 2 m + (2*m-2)*Nat.clog 2 I.growth)*(2*m)) ≤
    (block i).modulus
  primes : List ℕ
  nodup : primes.Nodup
  prime : ∀ r ∈ primes, r.Prime
  product : (∏ i, (block i).modulus) = ∏ r ∈ primes.toFinset, r
  total_size : 2^((I.height+3)*(2*m)) ≤ ∏ r ∈ primes.toFinset, r
  point : (r : ℕ) → ZMod r
  root : ∀ r ∈ primes, I.F.eval₂ (Int.castRingHom (ZMod r)) (point r) = 0
  compatible : ∀ r ∈ primes, ∃ i, r ∣ (block i).modulus ∧
    ((block i).root : ZMod r) = point r

variable {I : Input p m}

namespace Plan

variable (P : Plan I)

/-- Twice this number is the CRT precision scale. -/
def halfScale : ℤ := 2^Nat.clog 2 (4 * P.primes.length)

theorem scale_bound : 4 * (P.primes.toFinset.card : ℤ) ≤ P.halfScale := by
  rw [halfScale, List.toFinset_card_of_nodup P.nodup]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4 * P.primes.length)

/-- One sequential pass over the short vectors. Reduce after each multiplication
to keep the accumulator in the power basis. -/
def multiply {r : ℕ} (F : (ZMod r)[X]) (f : ℕ → (ZMod r)[X]) (n : ℕ) : (ZMod r)[X] :=
  n.fold (fun i _ a => (a * f i) %ₘ F) (1 %ₘ F)

theorem multiply_eq {r : ℕ} {F : (ZMod r)[X]} (hf : F.Monic)
    (f : ℕ → (ZMod r)[X]) (n : ℕ) :
    multiply F f n = (∏ i ∈ range n, f i) %ₘ F := by
  induction n with
  | zero => simp [multiply]
  | succ n ih =>
    rw [multiply, Nat.fold_succ, prod_range_succ]
    unfold multiply at ih
    rw [ih]
    apply modByMonic_eq_of_dvd_sub hf
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _

private def factor (r i : ℕ) : (ZMod r)[X] :=
  if hi : i < P.n then
    ((P.block ⟨i,hi⟩).vector I.hm).map (Int.castRingHom (ZMod r))
  else 0

/-- One power-basis coordinate of the product of the local short vectors. -/
def coord (j r : ℕ) : ZMod r :=
  (multiply (I.F.map (Int.castRingHom (ZMod r))) (P.factor r) P.n).coeff j

theorem coord_eq (j r : ℕ) :
    P.coord j r = Blocks.coordinate I.F univ (fun i => (P.block i).vector I.hm) j r := by
  rw [coord, multiply_eq (I.monic.map _), ← Fin.prod_univ_eq_prod_range, Blocks.coordinate]
  simp only [factor, Fin.isLt, dite_true, Fin.eta]

/-- Choose an invertible coordinate by scanning for the first nonzero
coefficient in characteristic p. -/
def chosen : ℕ :=
  (DLog.AuxStream.findFirst (fun j => decide (P.coord j p ≠ 0)) m).getD 0

/-- Reconstruct using one scalar value per prime, in the supplied order. -/
def answer (w : (r : ℕ) → ZMod r) : ℕ :=
  let a := P.coord P.chosen
  let c := Blocks.Centered.stream P.primes (fun r => a r * w r) P.halfScale (p^m)
  (-c * (a (p^m))⁻¹).val

/-- Correct evaluation of the digit polynomial at a single root per prime. -/
def Samples (u : ℕ) (w : (r : ℕ) → ZMod r) : Prop :=
  ∀ r ∈ P.primes, w r = (I.digitSum u).eval₂ (Int.castRingHom (ZMod r)) (P.point r)

theorem sample_at_block {u : ℕ} {w : (r : ℕ) → ZMod r} (hs : P.Samples u w)
    (r : ℕ) (hr : r ∈ P.primes.toFinset) :
    ∃ i ∈ univ, r ∣ (P.block i).modulus ∧
      ((I.F.eval (P.block i).root : ℤ) : ZMod r) = 0 ∧
      w r = (((I.digitSum u).eval (P.block i).root : ℤ) : ZMod r) := by
  have hn := List.mem_toFinset.mp hr
  obtain ⟨i,hi,he⟩ := P.compatible r hn
  let φ := Int.castRingHom (ZMod r)
  have point : φ (P.block i).root = P.point r := he
  refine ⟨i, mem_univ _, hi, ?_, ?_⟩
  · change φ (I.F.eval (P.block i).root) = 0
    rw [← eval₂_at_apply φ, point]
    exact P.root r hn
  · change w r = φ ((I.digitSum u).eval (P.block i).root)
    rw [← eval₂_at_apply φ, point]
    exact hs r hn

/-- The local threshold suffices for the short-vector inequality. -/
theorem block_bound (i : Fin P.n) :
    ((m : ℤ) * 2^m * (I.growth : ℤ)^(2*m-2))^(2*m) ≤ (P.block i).modulus := by
  have ha : (m : ℤ) ≤ 2^Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  have hb : (I.growth : ℤ) ≤ 2^Nat.clog 2 I.growth := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) I.growth
  exact (Blocks.block_size (Int.ofNat_le.mpr I.growth_pos) ha hb).trans (by exact_mod_cast P.local_size i)

variable [Fact p.Prime]

theorem nonzero_iff_unit (j : ℕ) :
    P.coord j p ≠ 0 ↔ IsUnit (P.coord j (p^m)) := by
  rw [coord_eq, coord_eq, Blocks.coordinate_eq I.monic, Blocks.coordinate_eq I.monic]
  constructor
  · exact Blocks.unit_of_nonzero I.hm
  · intro h
    have he := (h.map (Concrete.lower p I.hm)).ne_zero
    rwa [map_intCast] at he

theorem chosen_spec (exists_unit : ∃ j < m, IsUnit (P.coord j (p^m))) :
    P.chosen < m ∧ IsUnit (P.coord P.chosen (p^m)) := by
  have he : ((range m).filter fun j => P.coord j p ≠ 0).Nonempty := by
    obtain ⟨j,hj,hunit⟩ := exists_unit
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, (P.nonzero_iff_unit _).mpr hunit⟩⟩
  simp only [chosen, DLog.AuxStream.findFirst_eq, decide_eq_true_eq]
  obtain ⟨hj,hne⟩ := mem_filter.mp (DLog.Auxiliary.firstIndex_mem he)
  exact ⟨mem_range.mp hj, (P.nonzero_iff_unit _).mp hne⟩

/-- All invertible coordinates give the same answer. -/
theorem recover_all {u : ℕ} (hu : u < p^m) {w : (r : ℕ) → ZMod r} (hs : P.Samples u w) :
    (∃ j < m, IsUnit (P.coord j (p^m))) ∧
    ∀ j < m, IsUnit (P.coord j (p^m)) →
      Blocks.recover I.F univ (fun i => (P.block i).vector I.hm)
        j (p^m) P.primes.toFinset w P.halfScale = I.count u := by
  have hc : Blocks.Height.mass I.A ≤ (I.growth : ℤ) := by
    rw [Input.mass_eq I.nonnegative]
    exact I.growth_ge
  simp only [coord_eq]
  exact Blocks.count_of_blocks (s := univ) (D := P.primes.toFinset)
    (H := I.height) (L := P.halfScale) (w := w) I.hm I.degree I.defining I.irreducible
    (Int.ofNat_le.mpr I.growth_pos) hc ((I.count_le u).trans_lt hu) (I.filter_identity hu)
    (I.height_bound hu) P.block (fun i _ => P.coprime i) (fun i _ => P.block_bound i)
    (fun r hr => P.prime r (List.mem_toFinset.mp hr))
    (by simpa only [Nat.cast_prod] using congrArg (fun v : ℕ => (v : ℤ)) P.product)
    (by simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using
      Int.ofNat_le.mpr P.total_size)
    (P.sample_at_block hs) (by unfold halfScale; positivity) P.scale_bound

omit [Fact p.Prime] in
theorem answer_eq (w : (r : ℕ) → ZMod r) :
    P.answer w = Blocks.recover I.F univ (fun i => (P.block i).vector I.hm)
      P.chosen (p^m) P.primes.toFinset w P.halfScale := by
  rw [answer, Blocks.Centered.stream_eq P.nodup]
  simp only [Blocks.recover, coord_eq]

/-- Composition of the lifted filter, digit height, local bases and
signed CRT. The algorithm chooses the coordinate independently of u. -/
theorem answer_correct {u : ℕ} (hu : u < p^m) {w : (r : ℕ) → ZMod r} (hs : P.Samples u w) :
    P.answer w = I.count u := by
  have h := P.recover_all hu hs
  obtain ⟨hj,hunit⟩ := P.chosen_spec h.1
  exact (P.answer_eq w).trans (h.2 P.chosen hj hunit)

end Plan

/-! ## Recovering the least exponent -/

namespace Input

open DLog.FiniteField (bisect solve)

variable (I : Input p m)

/-- The negative outcome excludes all natural exponents. The positive
outcome gives the least solution, with its explicit range bound. -/
def Correct : Option ℕ → Prop
  | none => ∀ i : ℕ, (I.project I.g)^i ≠ I.project I.h
  | some i => i < p^m-1 ∧ IsLeast {j : ℕ | (I.project I.g)^j = I.project I.h} i

theorem count_zero (u : ℕ) : I.count u = 0 ↔ ∀ i < u, (I.project I.g)^i ≠ I.project I.h := by
  rw [← Nat.le_zero, ← not_lt, I.count_pos]
  simp

theorem bisect_correct {query : ℕ → ℕ} (hc : ∀ u < p^m, query u = I.count u)
    {k lo hi : ℕ} (hlo : I.count lo = 0) (hhi : 0 < I.count hi)
    (hcap : hi < p^m) (hwidth : hi-lo ≤ 2^k) :
    I.Correct (some (bisect query k lo hi - 1)) := by
  induction k generalizing lo hi with
  | zero =>
    obtain ⟨i,hi',he⟩ := (I.count_pos hi).mp hhi
    have before := (I.count_zero lo).mp hlo
    have hleast (j : ℕ) (hj : (I.project I.g)^j = I.project I.h) : lo ≤ j :=
      le_of_not_gt fun h => before j h hj
    have hle := hleast i he
    rw [pow_zero] at hwidth
    rw [bisect, show hi-1 = i by omega, Correct]
    exact ⟨by omega, he, fun j hj => by have := hleast j hj; omega⟩
  | succ k ih =>
    have hlt : lo < hi := by
      obtain ⟨i,hi',he⟩ := (I.count_pos hi).mp hhi
      exact lt_of_not_ge fun h => (I.count_zero lo).mp hlo i (hi'.trans_le h) he
    have hmid : (lo+hi)/2 < p^m := by omega
    rw [pow_succ] at hwidth
    rw [bisect]
    simp only [hc _ hmid]
    split
    · rename_i ht
      exact ih ht hhi hcap (by omega)
    · rename_i ht
      exact ih hlo (Nat.pos_of_ne_zero ht) hmid (by omega)

/-- A single full-prefix test followed by at most ceil(log₂ Q) midpoint
tests suffices, with no hypothesis on the order of g. -/
theorem search_correct [Fact p.Prime] {query : ℕ → ℕ}
    (hc : ∀ u < p^m, query u = I.count u) : I.Correct (solve (p^m) query) := by
  have hq := I.size_gt_one
  have hmax : p^m-1 < p^m := by omega
  rw [solve, hc _ hmax]
  split
  · rename_i hz
    intro i hi
    have ht := Nat.mod_lt i (show 0 < p^m-1 by omega)
    exact (I.count_zero _).mp hz _ ht ((pow_eq_pow_mod i I.period).symm.trans hi)
  · rename_i hz
    exact I.bisect_correct hc (by simp [count]) (Nat.pos_of_ne_zero hz) hmax
      ((Nat.sub_le _ _).trans (hmax.le.trans (Nat.le_pow_clog (by decide) _)))

end Input

/-- Accept a callback supplying one scalar value for a given prefix
and prime. The count uses the same block plan at every midpoint. -/
def solveSamples (P : Plan I) (w : ℕ → (r : ℕ) → ZMod r) : Option ℕ :=
  DLog.FiniteField.solve (p^m) (fun u => P.answer (w u))

theorem solveSamples_correct [Fact p.Prime] (P : Plan I) {w : ℕ → (r : ℕ) → ZMod r}
    (hw : ∀ u < p^m, P.Samples u (w u)) : I.Correct (solveSamples P w) :=
  I.search_correct fun u hu => P.answer_correct hu (hw u hu)

/-! ## The d²+d digit bases and the rectangular decomposition -/

namespace Input

variable (I : Input p m)

/-- Source of the bilinear rows (some a) and the linear row (none). -/
def source : Option (Fin I.d) → AdjoinRoot I.lifted
  | none => I.t
  | some i => I.g^(I.B^i.val)

/-- Representatives of the lifted digit bases. In particular, forming
a large integer representative of g^(i*j) is unnecessary. -/
def digitBase (a : Option (Fin I.d)) (b : Fin I.d) : ℤ[X] :=
  Digits.rep (I.monic.map _) (((I.source a)^(p^m))^(I.B^b.val))

def term (x y : Fin I.d → ℕ) : ℤ[X] :=
  (∏ b, I.digitBase none b ^ y b) *
    ∏ a, ∏ b, I.digitBase (some a) b ^ (x a * y b)

def indices (u : ℕ) := activePairs I.d I.B u (p^m-1)

def box (u : ℕ) (k : Fin I.d × Fin I.d) := pairBox I.B u (p^m-1) k

theorem index_bound (u : ℕ) : (I.indices u).card ≤ I.d^2 :=
  card_activePairs_le _ _ _ _

theorem row_eq (a : Option (Fin I.d)) (x j : ℕ) :
    Digits.row (I.monic.map _) (I.source a) I.B I.d x j =
      ∏ b, I.digitBase a b ^ (x * vec I.d I.B j b) := by
  rw [Digits.row, ← Fin.prod_univ_eq_prod_range]
  rfl

theorem sum_terms (u : ℕ) :
    I.digitSum u =
    ∑ i ∈ range u, ∑ j ∈ range (p^m-1), I.term (vec I.d I.B i) (vec I.d I.B j) := by
  unfold digitSum Digits.evaluate
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold term
  congr 1
  · simpa only [source, one_mul] using I.row_eq none 1 j
  · exact prod_congr rfl fun a _ => I.row_eq (some a) (vec I.d I.B i a) j

variable [Fact p.Prime]

theorem sum_boxes {u : ℕ} (hu : u < p^m) :
    I.digitSum u = ∑ k ∈ I.indices u, ∑ z ∈ I.box u k, I.term z.1 z.2 := by
  rw [sum_terms]
  have hq := I.size_gt_one
  exact sum_prefix_active_pairs I.radix (hu.trans_le I.cover)
    ((show p^m-1 < p^m by omega).trans_le I.cover) I.term

theorem box_card_le {u : ℕ} (hu : u < p^m) {k : Fin I.d × Fin I.d} (hk : k ∈ I.indices u)
    {b : ℕ} (hb : p^m ≤ 2^b) : (I.box u k).card ≤ 2^(2*b) := by
  have hq := I.size_gt_one
  have hhi : p^m-1 < p^m := by omega
  have h := single_le_sum (f := fun j => (pairBox I.B u (p^m-1) j).card)
    (fun _ _ => Nat.zero_le _) hk
  unfold indices at h
  rw [sum_card_active_pairs I.radix (hu.trans_le I.cover) (hhi.trans_le I.cover)] at h
  rw [two_mul, pow_add]
  exact h.trans (Nat.mul_le_mul (hu.le.trans hb) (hhi.le.trans hb))

end Input

/-! ## The auxiliary scalar calculation -/

open DLog
open DLog.Auxiliary (bits bits_bounds generator generator_spec weight)
open DLog.RationalInput (value)
open Matrix

variable {r d : ℕ}

/-- One positive-frequency problem. B, u, v and k specify the rectangle
by its digit endpoints, without listing the points of the rectangle. -/
structure Task (d : ℕ) where
  b : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  k : Fin d × Fin d
  A : Matrix (Fin d) (Fin d) ℚ
  c : Fin d → ℚ

namespace Task

variable (T : Task d)

def points := pairBox T.B T.u T.v T.k

def phase (x y : Fin d → ℕ) : ℚ :=
  let X : Fin d → ℚ := fun i => x i
  let Y : Fin d → ℚ := fun j => y j
  X ⬝ᵥ (T.A *ᵥ Y) + T.c ⬝ᵥ Y

/-- Exact analytic comparison value. -/
def target : ℂ :=
  ∑ z ∈ T.points, Complex.exp (2 * Real.pi * Complex.I * (T.phase z.1 z.2 : ℂ))

/-- Only the value of a rational pair occurs in the comparison. -/
def Close (z : ℚ × ℚ) : Prop := ‖value z - T.target‖ ≤ ((2 : ℝ)^(20*T.b))⁻¹

end Task

namespace Local

variable (D : AuxStream.Data r d)

/-- Integer exponent of the auxiliary generator. -/
def exponent (z : (Fin d → ℕ) × (Fin d → ℕ)) : ℕ :=
  (∑ i, ∑ j, (D.coeff.get i).get j * (z.1 i * z.2 j)) +
    ∑ j, D.linear.get j * z.2 j

private def numerator (t : ℕ) (z : (Fin d → ℕ) × (Fin d → ℕ)) : ℕ :=
  (∑ i, ∑ j, (t * (D.coeff.get i).get j % (r-1)) * (z.1 i * z.2 j)) +
    ∑ j, (t * D.linear.get j % (r-1)) * z.2 j

private theorem numerator_mod (t : ℕ) (z : (Fin d → ℕ) × (Fin d → ℕ)) :
    t * exponent D z ≡ numerator D t z [MOD r-1] := by
  simp only [exponent, numerator, mul_add, mul_sum]
  apply Nat.ModEq.add
  · refine Nat.ModEq.sum fun i _ => Nat.ModEq.sum fun j _ => ?_
    rw [← mul_assoc]
    exact (Nat.mod_modEq _ _).symm.mul_right _
  · refine Nat.ModEq.sum fun j _ => ?_
    rw [← mul_assoc]
    exact (Nat.mod_modEq _ _).symm.mul_right _

def task (b B u v : ℕ) (k : Fin d × Fin d) (t : ℕ) : Task d :=
  ⟨b, B, u, v, k, D.matrix t, D.vector t⟩

private theorem phase_eq (b B u v : ℕ) (k : Fin d × Fin d) (t : ℕ)
    (z : (Fin d → ℕ) × (Fin d → ℕ)) :
    (task D b B u v k t).phase z.1 z.2 = (numerator D t z : ℚ) / ((r-1 : ℕ) : ℚ) := by
  simp only [Task.phase, task, AuxStream.Data.matrix, AuxStream.Data.vector,
    mulVec, dotProduct, Matrix.of_apply, Auxiliary.reduced, numerator,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_div, sum_div, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · refine sum_congr rfl fun j _ => ?_
    ring

/-- Reducing each individual coefficient modulo one gives the same character. -/
theorem target_eq [Fact r.Prime] (b B u v : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    (task D b B u v k t).target =
      Fourier.boxTransform (pairBox B u v k) (exponent D) (r-1) t := by
  refine sum_congr rfl fun z _ => ?_
  rw [phase_eq D b B u v k t z, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact (Auxiliary.term_of_modEq (Auxiliary.order_pos r) (numerator_mod D t z)).symm

end Local

namespace Plan

variable (P : Plan I)

/-- Evaluate an integer polynomial at the chosen root over the auxiliary field. -/
def atPoint (r : ℕ) : ℤ[X] →+* ZMod r :=
  eval₂RingHom (Int.castRingHom (ZMod r)) (P.point r)

/-- The plan must avoid zeros of all digit bases at each selected point. -/
def Usable : Prop :=
  ∀ r ∈ P.primes, ∀ a b, P.atPoint r (I.digitBase a b) ≠ 0

/-- Scan the powers of the auxiliary generator separately for each base. -/
def prepare (r : ℕ) : AuxStream.Data r I.d :=
  let w := AuxStream.root r
  { w := w
    coeff := Vector.ofFn fun i => Vector.ofFn fun j =>
      AuxStream.logarithm w (P.atPoint r (I.digitBase (some i) j))
    linear := Vector.ofFn fun j =>
      AuxStream.logarithm w (P.atPoint r (I.digitBase none j)) }

theorem generator_eq (r : ℕ) : (P.prepare r).w = generator r := AuxStream.root_eq r

theorem exponent_eq (hP : P.Usable) (hr : r ∈ P.primes) (x y : Fin I.d → ℕ) :
    (P.prepare r).w ^ Local.exponent (P.prepare r) (x,y) = P.atPoint r (I.term x y) := by
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  have h (a : Option (Fin I.d)) (b : Fin I.d) :
      generator r ^ AuxStream.logarithm (generator r) (P.atPoint r (I.digitBase a b)) =
        P.atPoint r (I.digitBase a b) := by
    rw [AuxStream.logarithm_eq]
    exact (Auxiliary.tableLog_spec (generator_spec r) (hP r hr a b)).2
  rw [Local.exponent, pow_add, Input.term, _root_.map_mul, mul_comm]
  simp only [← prod_pow_eq_pow_sum, _root_.map_prod, map_pow, prepare, AuxStream.root_eq,
    Vector.get_ofFn]
  congr 1
  · exact prod_congr rfl fun j _ => by rw [pow_mul, h]
  · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [pow_mul, h]

/-- The negative weight transform is fixed by the rational unit-root algorithm. -/
def negative (r t : ℕ) : ℚ × ℚ :=
  AuxStream.negative (p^m) r t (P.prepare r).w

theorem negative_error [Fact r.Prime] (t : ℕ) :
    ‖value (P.negative r t) - Auxiliary.factorF (P.prepare r).w t‖ ≤
      ((2 : ℝ)^(20 * bits (p^m) r))⁻¹ := by
  have h : P.negative r t = RationalInput.transform (Exponentials.negativeRoot (p^m)) r t := by
    rw [negative, AuxStream.negative, AuxStream.sum_eq]
    apply Prod.ext <;> simp only [RationalInput.transform, Prod.fst_sum, Prod.snd_sum, generator_eq]
  rw [h, RationalInput.value_transform, generator_eq]
  exact Auxiliary.factorF_error _ (bits_bounds (p^m) r).2.2 t
    (E := fun s => value (Exponentials.negativeRoot (p^m) r t s))
    (fun s _ => Exponentials.negativeRoot_error (p^m) r t s)

/-- Coefficients of the positive transform are known rationals in [0,1). -/
def task (u r : ℕ) (k : Fin I.d × Fin I.d) (t : ℕ) : Task I.d :=
  Local.task (P.prepare r) (bits (p^m) r) I.B u (p^m-1) k t

theorem coefficients (u : ℕ) (hr : r ∈ P.primes) (k : Fin I.d × Fin I.d) (t : ℕ) :
    (∀ i j, (P.task u r k t).A i j ∈ Set.Ico (0 : ℚ) 1) ∧
    (∀ j, (P.task u r k t).c j ∈ Set.Ico (0 : ℚ) 1) := by
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  exact ⟨fun _ _ => Auxiliary.reduced_mem (Auxiliary.order_pos r) _ _,
         fun _ => Auxiliary.reduced_mem (Auxiliary.order_pos r) _ _⟩

/-- Prefix-specific accuracy is needed only at the frequencies and
nonempty boxes used by the scan. -/
def AccurateAt (S : Task I.d → ℚ × ℚ) (u : ℕ) : Prop :=
  ∀ r ∈ P.primes, ∀ k ∈ I.indices u, ∀ t ∈ range (r-1),
    (P.task u r k t).Close (S (P.task u r k t))

/-- Filter by digit tests so no rectangle of points needs to be built. -/
def keys (I : Input p m) (u : ℕ) : Finset (Fin I.d × Fin I.d) :=
  univ.filter fun k => DLog.FiniteField.digit I.B u k.1.val ≠ 0 ∧
    DLog.FiniteField.digit I.B (p^m-1) k.2.val ≠ 0

theorem keys_eq (u : ℕ) : keys I u = I.indices u := by
  ext k
  simp [keys, Input.indices, activePairs, pairBox, nonempty_iff_ne_empty, product_eq_empty,
    box_empty_iff I.radix]

/-- One rational multiply-add per frequency, followed by a single rounding. -/
def roundBox (I : Input p m) (D : AuxStream.Data r I.d) (S : Task I.d → ℚ × ℚ) (u : ℕ)
    (k : Fin I.d × Fin I.d) : ℤ :=
  let v := AuxStream.sum (r-1) fun t =>
    RationalInput.realProduct (AuxStream.negative (p^m) r t D.w)
      (S (Local.task D (bits (p^m) r) I.B u (p^m-1) k t))
  round (v / ((r-1 : ℕ) : ℚ))

/-- The scalar value uses the same small logarithm table for all boxes
at the selected root. -/
def scalar (S : Task I.d → ℚ × ℚ) (u r : ℕ) : ZMod r :=
  let D := P.prepare r
  ∑ k ∈ keys I u, (roundBox I D S u k : ZMod r)

variable [Fact p.Prime]

/-- Each rounded box recovers the signed integer sum of the weights. -/
theorem roundBox_eq {S : Task I.d → ℚ × ℚ} {u : ℕ} (hu : u < p^m)
    (hs : P.AccurateAt S u) (hr : r ∈ P.primes)
    {k : Fin I.d × Fin I.d} (hk : k ∈ I.indices u) :
    roundBox I (P.prepare r) S u k =
      ∑ z ∈ I.box u k, weight (P.prepare r).w (Local.exponent (P.prepare r) z % (r-1)) := by
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  let b := bits (p^m) r
  obtain ⟨hb,hq,hr'⟩ := bits_bounds (p^m) r
  have hbox := I.box_card_le hu hk hq
  let T := fun t => S (P.task u r k t)
  have he : roundBox I (P.prepare r) S u k = RationalInput.rounded (r-1) (P.negative r) T := by
    rw [roundBox, AuxStream.sum_eq]
    rfl
  rw [he, RationalInput.rounded_eq]
  refine Fourier.recover_from_factors (Auxiliary.order_pos r)
    (I.box u k) (Local.exponent (P.prepare r)) (weight (P.prepare r).w)
    hb (fun t _ => Auxiliary.norm_factorF _ t hr') ?_ (fun t _ => P.negative_error t) ?_
  · intro t _
    exact (Fourier.norm_boxTransform _ _ _ _).trans (by exact_mod_cast hbox)
  · intro t ht
    have h := hs r hr k hk t ht
    rw [Task.Close, task, Local.target_eq] at h
    exact h

/-- Per-box rounding followed by reduction modulo the local prime yields
the scalar sample required by the block theorem. -/
theorem scalar_correct (hp : P.Usable) {S : Task I.d → ℚ × ℚ}
    {u : ℕ} (hu : u < p^m) (hs : P.AccurateAt S u) : P.Samples u (P.scalar S u) := by
  intro r hr
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  have hw : IsPrimitiveRoot (P.prepare r).w (r-1) := by
    rw [generator_eq]
    exact generator_spec r
  change P.scalar S u r = P.atPoint r (I.digitSum u)
  rw [scalar, keys_eq, I.sum_boxes hu, _root_.map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [P.roundBox_eq hu hs hr hk, Int.cast_sum, _root_.map_sum]
  exact sum_congr rfl fun z _ => (Auxiliary.weight_cast hw _).trans (P.exponent_eq hp hr z.1 z.2)

end Plan

/-- A full prefix query with one positive-frequency estimator as its sole
analytic input. All remaining approximations use the rational algorithm. -/
def query (P : Plan I) (S : Task I.d → ℚ × ℚ) (u : ℕ) : ℕ :=
  P.answer (P.scalar S u)

/-- Conditional exact prefix recovery. The level of accuracy is uniform
across boxes and is measured before averaging. -/
theorem prefix_correct [Fact p.Prime] (P : Plan I) (hp : P.Usable)
    {S : Task I.d → ℚ × ℚ} {u : ℕ} (hu : u < p^m) (hs : P.AccurateAt S u) :
    query P S u = I.count u := P.answer_correct hu (P.scalar_correct hp hu hs)

/-- Full-prefix membership test followed, if necessary, by bisection. -/
def solve (P : Plan I) (S : Task I.d → ℚ × ℚ) : Option ℕ :=
  DLog.FiniteField.solve (p^m) (query P S)

/-- The count, the coefficient height, the auxiliary logarithms, the
negative transform, local rounding, CRT and search are all derived.
Only the positive-frequency estimates are supplied to the analytic step. -/
theorem solve_correct [Fact p.Prime] (P : Plan I) (hp : P.Usable)
    {S : Task I.d → ℚ × ℚ} (hs : ∀ u < p^m, P.AccurateAt S u) :
    match solve P S with
    | none => ∀ i : ℕ, (I.project I.g)^i ≠ I.project I.h
    | some i => i < p^m-1 ∧ IsLeast {j : ℕ | (I.project I.g)^j = I.project I.h} i := by
  have h : I.Correct (solve P S) :=
    I.search_correct fun u hu => prefix_correct P hp hu (hs u hu)
  cases he : solve P S <;> rw [he] at h <;> exact h

/-! ## Interface for a uniform analytic estimate -/

/-- The usual radix for at most ceil(log₂ Q) digit positions. -/
def Input.Fits (I : Input p m) : Prop :=
  0 < I.d ∧ I.d ≤ Nat.clog 2 (p^m) ∧ I.B = DLog.FiniteField.radix (p^m) I.d

namespace Task

variable (T : Task d)

/-- Every nonempty rectangle used by a fitted input obeys these conditions.
The common denominator applies simultaneously to both coefficient arrays. -/
structure Valid : Prop where
  dimension : d ∈ Set.Icc 1 T.b
  radix : 0 < T.B
  budget : T.B^d ≤ 2^(2*T.b)
  endpoints : T.u < T.B^d ∧ T.v < T.B^d
  sides : ∀ i : Fin d,
    (∃ l h : ℕ, l < h ∧ h ≤ T.B ∧ side T.B T.u T.k.1 i = Ico l h) ∧
    (∃ l h : ℕ, l < h ∧ h ≤ T.B ∧ side T.B T.v T.k.2 i = Ico l h)
  volume : T.points.card ≤ 2^(2*T.b)
  denominator : ∃ q : ℕ, 0 < q ∧ q ≤ 2^T.b ∧
    (∀ i j, ∃ a < q, T.A i j = (a : ℚ)/q) ∧ (∀ j, ∃ a < q, T.c j = (a : ℚ)/q)

end Task

theorem Input.radix_budget (fit : I.Fits) (r : ℕ) :
    I.B^I.d ≤ 2^(2*bits (p^m) r) := by
  obtain ⟨hd,hupper,he⟩ := fit
  let n := Nat.clog 2 (p^m)
  have hdiv : n ⌈/⌉ I.d ≤ n / I.d + 1 := by
    rw [ceilDiv_le_iff_le_mul hd, mul_add, mul_one]
    have := Nat.div_add_mod n I.d
    have := Nat.mod_lt n hd
    omega
  have hprod := Nat.mul_le_mul_left I.d hdiv
  rw [mul_add, mul_one] at hprod
  have := Nat.div_add_mod n I.d
  rw [he, DLog.FiniteField.radix, ← pow_mul, mul_comm _ I.d]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  unfold n at *
  omega

theorem Plan.task_valid [Fact p.Prime] (P : Plan I) (fit : I.Fits)
    {u : ℕ} (hu : u < p^m) (hr : r ∈ P.primes)
    {k : Fin I.d × Fin I.d} (hk : k ∈ I.indices u) (t : ℕ) :
    (P.task u r k t).Valid := by
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  obtain ⟨_,hq,hr'⟩ := bits_bounds (p^m) r
  have hsize := I.size_gt_one
  have hn := Auxiliary.order_pos r
  refine ⟨⟨fit.1, fit.2.1.trans (Nat.le_add_right _ _)⟩, I.radix, Input.radix_budget fit r,
    ⟨hu.trans_le I.cover, (show p^m-1 < p^m by omega).trans_le I.cover⟩,
    activePairs_side_intervals I.radix hk, I.box_card_le hu hk hq, ?_⟩
  refine ⟨r-1, hn, (Nat.sub_le r 1).trans hr', ?_, ?_⟩
  · intro i j
    exact ⟨_, Nat.mod_lt (t * ((P.prepare r).coeff.get i).get j) hn, rfl⟩
  · intro j
    exact ⟨_, Nat.mod_lt (t * (P.prepare r).linear.get j) hn, rfl⟩

/-- A bound on positive-frequency sums for valid rational rectangles alone
suffices for the complete search with the supplied block certificates. -/
theorem solve_from_boxes [Fact p.Prime] (P : Plan I) (hp : P.Usable) (fit : I.Fits)
    {S : Task I.d → ℚ × ℚ} (hs : ∀ T : Task I.d, T.Valid → T.Close (S T)) :
    I.Correct (solve P S) := by
  refine I.search_correct fun u hu => prefix_correct P hp hu ?_
  exact fun r hr k hk t _ => hs _ (P.task_valid fit hu hr hk t)

/-! ## Direct reference estimates

The direct finite sum shows that the local accuracy conditions are
consistent. It enumerates the rectangle, so it is intended for verification
and carries no subexponential time claim.
-/

/-- Rational pointwise evaluation using the verified unit-root approximation. -/
def reference (T : Task d) : ℚ × ℚ :=
  ∑ z ∈ T.points, Exponentials.unitRoot (T.phase z.1 z.2) (22*T.b)

theorem reference_close (T : Task d) (h : T.points.card ≤ 2^(2*T.b)) :
    T.Close (reference T) := by
  have hv : value (reference T) =
      ∑ z ∈ T.points, value (Exponentials.unitRoot (T.phase z.1 z.2) (22*T.b)) := by
    apply Complex.ext <;> simp [reference, value, Complex.re_sum, Complex.im_sum, Prod.fst_sum, Prod.snd_sum]
  rw [Task.Close, hv, Task.target, ← one_div, ← _root_.one_div_pow]
  exact Precision.sum_error_le (n := 22*T.b) (m := 20*T.b) _ _ _ h
    (fun _ _ => Exponentials.unitRoot_error _ _) (by omega)

/-- A specialization with no hypothesis on an analytic estimator. -/
theorem reference_correct [Fact p.Prime] (P : Plan I) (hp : P.Usable) :
    I.Correct (solve P reference) := by
  refine I.search_correct fun u hu => prefix_correct P hp hu ?_
  intro r hr k hk t _
  let _ : Fact r.Prime := ⟨P.prime r hr⟩
  exact reference_close _ (I.box_card_le hu hk (bits_bounds (p^m) r).2.1)

end

end PrefixBlocks
