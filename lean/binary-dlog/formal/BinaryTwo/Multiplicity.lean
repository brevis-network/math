import BinaryTwo.Interpolation
import BinaryTwo.Divide
import BinaryHermite.Read
import BinaryHermite.Power

/-!
# Reading both half-digits from polynomial multiplicities

For an arbitrary solution, the auxiliary products change the two orders
by s-a and b+1 respectively. A bound on residues of these orders gives
the first approximation. After centering, the complementary products
themselves provide enough factors for the division argument. The
explicit true solution attains both resulting lower bounds at once.
-/

namespace BinaryTwo.Multiplicity

open BinaryHermite BinaryLog.Radix Polynomial

variable {K : Type*} [Field K] {d s : ℕ} {D A P : K[X]} {u : K}

theorem read_powers (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (i : Fin d) :
    read b (powers b y) i = y i := by
  simpa only [actual,map_one,one_mul] using congrFun (read_actual hb hi y one_ne_zero) i

theorem read_F_pow (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (k : ℕ) (i : Fin d) :
    read b ((F b)^k) i = k := by
  rw [F,← Finset.prod_pow]
  exact read_powers b hb hi (fun _ => k) i

theorem read_lower (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (k : ℕ) (hp : P ≠ 0) (h : F b ^ k ∣ P) (i : Fin d) :
    k ≤ read b P i := by
  exact (read_F_pow b hb hi k i).ge.trans
    (rootMultiplicity_le_rootMultiplicity_of_dvd hp h _)

theorem read_trueA (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (s x : ℕ) (hu : u ≠ 0) (i : Fin d) :
    read b (trueA s x b u) i = s - low s d x i :=
  congrFun (read_actual hb hi (fun j => s-low s d x j) (inv_ne_zero hu)) i

theorem read_right (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (s x : ℕ) (u : K) (hg : rightPoly s x b u A ≠ 0) (i : Fin d) :
    read b (rightPoly s x b u A) i = read b A i + low s d x i + 1 := by
  have hleft : C u * A ≠ 0 := left_ne_zero_of_mul hg
  rw [BinaryHermite.read,rightPoly,rootMultiplicity_mul hg,rootMultiplicity_mul hleft,rootMultiplicity_C,
    zero_add,add_assoc]
  exact congrArg (_ + ·) (read_powers b hb hi (fun j => low s d x j + 1) i)

theorem common_power (b : Fin d → K) (y : Fin d → ℕ) {k : ℕ} (h : ∀ i, k ≤ y i) :
    F b ^ k ∣ powers b y := by
  unfold F powers
  rw [← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (h i))

/-- Before either division, all auxiliary factors already have order
strictly above the residue bound. -/
theorem central (sz : Size d s) (b : Fin d → K) (x : ℕ) (u : K) (hc : Central s d x) :
    F (fun j => b j ^ s) ^ (4*d+5) ∣ leftPoly s x b D ∧
      F b ^ (4*d+5) ∣ rightPoly s x b u A := by
  have := sz.hd
  have := sz.hs
  constructor
  · apply dvd_mul_of_dvd_right
    apply common_power
    intro i
    have := hc i
    omega
  · apply dvd_mul_of_dvd_right
    apply common_power
    intro i
    have := hc i
    omega

variable [CharP K 2]

theorem raised_injective (sz : Size d s) (b : Fin d → K) (hi : Function.Injective b) :
    Function.Injective (fun j => b j ^ s) :=
  (BinaryHermite.Power.frobenius_injective sz.spow).comp hi

theorem read_trueD (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (i : Fin d) :
    read (fun j => b j ^ s) (trueD s x b) i = high s d x i + 1 :=
  read_powers _ (fun j => pow_ne_zero s (hb j)) (raised_injective sz b hi)
    (fun j => high s d x j + 1) i

theorem read_left (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (hw : leftPoly s x b D ≠ 0) (i : Fin d) :
    read (fun j => b j ^ s) (leftPoly s x b D) i =
      read (fun j => b j ^ s) D i + s - high s d x i := by
  have hs : 0 < s := by have := sz.hd; have := sz.hs; omega
  have ha : high s d x i < s := (Nat.div_lt_iff_lt_mul hs).mpr
    (Nat.mod_lt _ (Nat.mul_pos hs hs))
  rw [BinaryHermite.read,leftPoly,rootMultiplicity_mul hw,Nat.add_sub_assoc ha.le]
  exact congrArg (_ + ·) (read_powers _ (fun j => pow_ne_zero s (hb j))
    (raised_injective sz b hi) (fun j => s-high s d x j) i)

/-- Convert the two residue inequalities to the arithmetic interface
used by the cyclic carry proof. -/
theorem approximate (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K)
    (hw : leftPoly s x b D ≠ 0) (hg : rightPoly s x b u A ≠ 0)
    (hW : ∀ ξ : K, ξ ≠ 0 → (leftPoly s x b D).rootMultiplicity ξ % s ≤ 4*d+4)
    (hG : ∀ ξ : K, ξ ≠ 0 → (rightPoly s x b u A).rootMultiplicity ξ % s ≤ 4*d+4) :
    Approximate s d x (read (fun j => b j ^ s) D) (read b A) := by
  intro i
  rw [← read_left sz b hb hi x hw i,← read_right b hb hi s x u hg i]
  exact ⟨hW _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero s (hb i)))),
    hG _ (neg_ne_zero.mpr (inv_ne_zero (hb i)))⟩

/-- Removing the auxiliary powers from the improved divisibility
gives a coordinatewise lower bound for each component of each solution. -/
theorem exact_bounds (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K)
    (hw : leftPoly s x b D ≠ 0) (hg : rightPoly s x b u A ≠ 0)
    (hW : F (fun j => b j ^ s) ^ (s+1) ∣ leftPoly s x b D)
    (hG : F b ^ (s+1) ∣ rightPoly s x b u A) :
    ∀ i, high s d x i + 1 ≤ read (fun j => b j ^ s) D i ∧ s - low s d x i ≤ read b A i := by
  intro i
  have hl := read_lower _ (fun j => pow_ne_zero s (hb j)) (raised_injective sz b hi)
    _ hw hW i
  have hr := read_lower b hb hi _ hg hG i
  rw [read_left sz b hb hi x hw i] at hl
  rw [read_right b hb hi s x u hg i] at hr
  omega

variable {Ω : Finset K} {R : K → K}

/-- Every solution to the first system gives a usable approximation. -/
theorem approximate_of_fits (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hfit : Fits d s Ω R D A) :
    Approximate s d x (read (fun j => b j ^ s) D) (read b A) := by
  obtain ⟨hw,hg,hdw,hdg,he⟩ := hfit.polys sz b x u hu hcard hz hF hR
  obtain ⟨hW,hG⟩ := hl _ _ hw hg hdw hdg he
  exact approximate sz b hb hi x u hw hg hW hG

/-- Every solution to the second system has at least the true orders.
The two components of the true solution attain them simultaneously. -/
theorem exact_of_fits (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hfit : Fits d s Ω R D A)
    (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) (hc : Central s d x) :
    ∀ i, high s d x i + 1 ≤ read (fun j => b j ^ s) D i ∧ s - low s d x i ≤ read b A i := by
  obtain ⟨hw,hg,hdw,hdg,he⟩ := hfit.polys sz b x u hu hcard hz hF hR
  obtain ⟨hvw,hvg⟩ := central (D:=D) (A:=A) sz b x u hc
  obtain ⟨hW,hG⟩ := Divide.upgrade sz b hb hi Ω hn hF hl _ _ hw hg hdw hdg he hvw hvg
  exact exact_bounds sz b hb hi x u hw hg hW hG

end BinaryTwo.Multiplicity
