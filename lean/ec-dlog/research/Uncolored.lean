import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The arithmetic part of uncolored.md. The mixed-radix input is given as
place values, with the low and high parts of each shift at every place.
All remainders are Euclidean, including on the negative wraps.
-/
namespace ECIdentity.Uncolored

open Finset

def digit (z D B : ℤ) : ℤ := z / D % B

def offset (d l : ℕ) : ℤ := (↑d + 2) * ↑l

theorem no_wrap_lt {x y B d : ℤ} (hB : 0 < B)
    (hs : d < y-x) (hl : y-x < B-d-1) (hx : x % B < d) :
    d ≤ y % B := by
  by_contra! hy
  have ax := Int.emod_nonneg x hB.ne'
  have ay := Int.emod_nonneg y hB.ne'
  have bx := Int.emod_add_mul_ediv x B
  have by' := Int.emod_add_mul_ediv y B
  by_cases hu : y / B ≤ x / B
  · have t := mul_le_mul_of_nonneg_left hu hB.le
    linarith
  · have hu' : x / B + 1 ≤ y / B := by omega
    have t := mul_le_mul_of_nonneg_left hu' hB.le
    linarith

theorem carry {D B S c lo hi : ℤ} (z : ℤ)
    (hD : 0 < D) (hl : 0 ≤ lo) (hl' : lo < D)
    (hs : S = lo+D*(c+B*hi)) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧
      digit (z+S) D B = (z/D+c+e)%B := by
  let e := (z%D+lo)/D
  have hz := Int.emod_nonneg z hD.ne'
  have hz' := Int.emod_lt_of_pos z hD
  refine ⟨e, Int.ediv_nonneg (by omega) hD.le, ?_, ?_⟩
  · have he : e < 2 := (Int.ediv_lt_iff_lt_mul hD).mpr (by omega)
    omega
  · have he : z + S = z%D+lo + D*(z/D+c+B*hi) := by
      rw [hs]
      linear_combination -(Int.emod_add_mul_ediv z D)
    rw [digit, he, Int.add_mul_ediv_left _ _ hD.ne']
    change (e+(z/D+c+B*hi))%B = _
    rw [show e+(z/D+c+B*hi) = z/D+c+e+B*hi by ring,
        Int.add_mul_emod_self_left]

theorem offsets_separated {d H l m : ℕ} {B e f : ℤ} (hlm : l < m)
    (hm : m < H) (hB : (↑d+2 : ℤ) * (↑H+1) ≤ B)
    (he : 0 ≤ e) (he' : e ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    (↑d : ℤ) ≤ (offset d m + f) - (offset d l + e) - 1 ∧
    (offset d m + f) - (offset d l + e) < B-↑d-1 := by
  have a : (↑l : ℤ)+1 ≤ ↑m := by omega
  have b : (↑m : ℤ)+1 ≤ ↑H := by omega
  have c : 0 ≤ (↑d : ℤ)+2 := by omega
  have h₁ := mul_le_mul_of_nonneg_left a c
  have h₂ := mul_le_mul_of_nonneg_left b c
  have h₃ := mul_nonneg c (show 0 ≤ (↑l : ℤ) by omega)
  unfold offset
  constructor <;> linarith

/-- For a fixed digit and wrap at most one shift can be bad. -/
theorem at_most_one {d H : ℕ} {B z : ℤ} (hB : (↑d+2 : ℤ)*(↑H+1) ≤ B)
    (e : Fin H → ℤ) (he : ∀ l, 0 ≤ e l ∧ e l ≤ 1)
    {l m : Fin H}
    (hl : (z + offset d l.val + e l)%B < ↑d)
    (hm : (z + offset d m.val + e m)%B < ↑d) : l = m := by
  have bp : 0 < B := by
    have h := mul_pos (show (0:ℤ) < ↑d+2 by omega) (show (0:ℤ) < ↑H+1 by omega)
    omega
  have bad (i j : Fin H) (hij : i.val < j.val)
      (hi : (z + offset d i.val + e i)%B < ↑d) :
      (↑d : ℤ) ≤ (z + offset d j.val + e j)%B := by
    have h := offsets_separated hij j.isLt hB (he i).1 (he i).2 (he j).1 (he j).2
    apply no_wrap_lt bp _ _ hi <;> linarith
  by_cases h : l.val < m.val
  · have := bad l m h hl
    omega
  by_cases h' : m.val < l.val
  · have := bad m l h' hm
    omega
  exact Fin.ext (by omega)

/-- Every shift has a carry at every digit and wrap, including for negative wraps. -/
theorem good_shift {d K H : ℕ} (size : d*K < H)
    (B : Fin d → ℤ) (bound : ∀ i, (↑d+2 : ℤ)*(↑H+1) ≤ B i)
    (z : Fin d → Fin K → ℤ)
    (e : Fin d → Fin K → Fin H → ℤ) (he : ∀ i k l, 0 ≤ e i k l ∧ e i k l ≤ 1) :
    ∃ l : Fin H, ∀ i k, (↑d : ℤ) ≤ (z i k + offset d l.val + e i k l) % B i := by
  classical
  by_contra! h
  choose i k bad using h
  let g : Fin H → Fin d × Fin K := fun l => (i l, k l)
  have inj : Function.Injective g := by
    intro l m eq
    have eqi : i l = i m := congrArg Prod.fst eq
    have eqk : k l = k m := congrArg Prod.snd eq
    have bl := bad l
    rw [eqi, eqk] at bl
    exact at_most_one (bound (i m)) _ (he (i m) (k m)) bl (bad m)
  have hcard := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega

theorem exists_good {d K H : ℕ} (size : d*K < H)
    (B D : Fin d → ℤ) (S : Fin H → ℤ) (z : Fin K → ℤ)
    (bound : ∀ i, (↑d+2 : ℤ)*(↑H+1) ≤ B i)
    (pos : ∀ i, 0 < D i)
    (parts : ∀ i l, ∃ lo hi, 0 ≤ lo ∧ lo < D i ∧
       S l = lo+D i*(offset d l.val+B i*hi)) :
    ∃ l, ∀ i k, (↑d : ℤ) ≤ digit (z k+S l) (D i) (B i) := by
  have aux (i : Fin d) (k : Fin K) (l : Fin H) :
      ∃ e : ℤ, (0 ≤ e ∧ e ≤ 1) ∧
      digit (z k+S l) (D i) (B i) = (z k/D i+offset d l.val+e)%B i := by
    obtain ⟨lo, hi, hl, hl', hs⟩ := parts i l
    obtain ⟨e, he, he', eq⟩ := carry (z k) (pos i) hl hl' hs
    exact ⟨e, ⟨he, he'⟩, eq⟩
  choose e he eq using aux
  obtain ⟨l, hl⟩ := good_shift size B bound (fun i k => z k / D i) e he
  exact ⟨l, fun i k => (eq i k l).symm ▸ hl i k⟩


/-- Subtracting a multiple of the complete radix product preserves the digit. -/
theorem high_invariant (z D B a : ℤ) (hd : 0 < D) :
    digit (z + D * B * a) D B = digit z D B := by
  rw [digit, digit, mul_assoc D B a, Int.add_mul_ediv_left _ _ hd.ne',
      Int.add_mul_emod_self_left]

/-- If all positions miss a place then their total contribution to it
    is a carry from below, strictly smaller than the number of positions. -/
theorem missing_place {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) {D B : ℤ}
    (hD : 0 < D) (hB : (↑d : ℤ) ≤ B)
    (missing : ∀ j, a j % (D*B) < D) :
    digit (∑ j, a j) D B < ↑d := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let lo (j : Fin d) := a j % (D*B)
  let hi (j : Fin d) := a j / (D*B)
  have hsum : ∑ j, a j = ∑ j, lo j + D * B * ∑ j, hi j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (Int.emod_add_mul_ediv _ _).symm)
  have pos : (0:ℤ) < D * B := mul_pos hD (by omega)
  have hl0 : 0 ≤ ∑ j, lo j :=
    Finset.sum_nonneg (fun _ _ => Int.emod_nonneg _ pos.ne')
  have hl : ∑ j, lo j < (↑d : ℤ) * D := by
    have h : ∑ j, lo j < ∑ _ : Fin d, D :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => missing j)
    simpa using h
  have div := (Int.ediv_lt_iff_lt_mul hD).mpr hl
  rw [hsum, high_invariant _ _ _ _ hD, digit,
      Int.emod_eq_of_lt (Int.ediv_nonneg hl0 hD.le) (lt_of_lt_of_le div hB)]
  exact div

theorem every_place_once {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (place : Fin d → Fin d) (D B : Fin d → ℤ)
    (pos : ∀ i, 0 < D i) (radices : ∀ i, (↑d : ℤ) ≤ B i)
    (outside : ∀ j i, place j ≠ i → a j % (D i * B i) < D i)
    (big : ∀ i, (↑d : ℤ) ≤ digit (∑ j, a j) (D i) (B i)) :
    Function.Bijective place := by
  apply Finite.surjective_iff_bijective.mp
  intro i
  by_contra! miss
  have hm := missing_place hd a (pos i) (radices i) (fun j => outside j i (miss j))
  exact (not_lt_of_ge (big i)) hm

/-- An item from a smaller place is smaller than D, while an item
    from a larger place is a multiple of the full place length D B. -/
theorem outside_place {a D B : ℤ} (ha : 0 ≤ a) (hD : 0 < D) (hB : 1 ≤ B)
    (outside : a < D ∨ ∃ b, a = D*B*b) : a % (D*B) < D := by
  rcases outside with ha' | ⟨b, he⟩
  · have h : D ≤ D*B := by nlinarith
    rwa [Int.emod_eq_of_lt ha (lt_of_lt_of_le ha' h)]
  · rw [he, Int.mul_emod_right]
    exact hD

theorem wraps {x S W τ k A r d : ℤ}
    (ha : 0 < A) (hr : 2*A < r) (hd : 1 ≤ d)
    (hx : 0 ≤ x) (hx' : x ≤ 4*A)
    (hs : 0 ≤ S) (hs' : S < A) (ht : 0 ≤ τ) (ht' : τ ≤ 4)
    (hw : 0 < W) (hw' : W < d*A) (he : W = x+S-τ*A+k*r) :
    -4 ≤ k ∧ k ≤ 2*d+4 := by
  have hp : 0 < r := by omega
  constructor
  · by_contra! h
    have hl : k ≤ -5 := by omega
    have h₁ := mul_le_mul_of_nonneg_right hl hp.le
    have h₂ := mul_nonneg ht ha.le
    linarith
  · by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right h.le hp.le
    have h₂ := mul_le_mul_of_nonneg_right ht' ha.le
    have h₃ := mul_le_mul_of_nonneg_left hr.le (show (0:ℤ) ≤ d by omega)
    nlinarith

theorem unique_wrap {a b k l A r z : ℤ}
    (ha : 0 ≤ a) (ha' : a < A) (hb : 0 ≤ b) (hb' : b < A)
    (hr : A < r) (h₁ : a = z + k*r) (h₂ : b = z + l*r) :
    k = l ∧ a = b := by
  have hp : 0 < r := by omega
  have eq : k = l := by
    by_cases h : k < l
    · have aux := mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) hp.le
      linarith
    by_cases h' : l < k
    · have aux := mul_le_mul_of_nonneg_right (show l+1 ≤ k by omega) hp.le
      linarith
    omega
  exact ⟨eq, by rw [h₁, h₂, eq]⟩

theorem five_targets {x S A : ℤ} (ha : 0 < A) (hx : 0 ≤ x) (hx' : x ≤ 4*A)
    (hs : 0 ≤ S) (hs' : S < A) :
    ∃ τ : ℤ, 0 ≤ τ ∧ τ ≤ 4 ∧ 0 ≤ x+S-τ*A ∧ x+S-τ*A < A := by
  refine ⟨(x+S)/A, Int.ediv_nonneg (by omega) ha.le, ?_, ?_, ?_⟩
  · have h : (x+S)/A < 5 := (Int.ediv_lt_iff_lt_mul ha).mpr (by omega)
    omega
  · linarith [Int.ediv_mul_le (x+S) ha.ne']
  · linarith [Int.lt_ediv_add_one_mul_self (x+S) ha]

end ECIdentity.Uncolored
#print axioms ECIdentity.Uncolored.no_wrap_lt
#print axioms ECIdentity.Uncolored.carry
#print axioms ECIdentity.Uncolored.offsets_separated
#print axioms ECIdentity.Uncolored.at_most_one
#print axioms ECIdentity.Uncolored.good_shift
#print axioms ECIdentity.Uncolored.exists_good
#print axioms ECIdentity.Uncolored.high_invariant
#print axioms ECIdentity.Uncolored.missing_place
#print axioms ECIdentity.Uncolored.every_place_once
#print axioms ECIdentity.Uncolored.outside_place
#print axioms ECIdentity.Uncolored.wraps
#print axioms ECIdentity.Uncolored.unique_wrap
#print axioms ECIdentity.Uncolored.five_targets
