import BinaryTwo.Rotation
import BinaryTwo.Bound
import BinaryTwo.Multiplicity
import BinaryTwo.Power
import BinaryTwo.Synthetic
import BinaryTwo.CachedFit
import BinaryHermite.NormalizeBasic

/-!
# Reconstruction by arbitrary solutions on rotated tables

Each solve is stored once before extracting all d upper multiplicities.
The second polynomial is only needed in the equations. The decoder
never computes its zeros or a basis of the affine solution space.
-/

namespace BinaryTwo.Rotation

open Polynomial BinaryLog.Radix
open BinaryHermite (UnitsAt actual read)
open BinaryHermite.Power (orbit)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [DecidableEq K] {d s x : ℕ}
  {μ Ω : Finset K} {η c β u : K} {R : K → K} {zs : List K}

def powerTable (R : K → K) (j : ℕ) (z : K) : K := R z ^ (2^j)

def orders (b : Fin d → K) (s : ℕ) (row : Pair d s K) : List ℕ :=
  let D := List.ofFn row.1
  List.ofFn fun i : Fin d => Synthetic.count (-(b i ^ s)⁻¹) (d*s) D

def tables (s : ℕ) (b : Fin d → K) (R : K → K)
    (solve : (K → K) → Pair d s K) : List (List ℕ) :=
  (List.range (2*s.log2)).map fun j => orders b s (solve (powerTable R j))

def observations (rows : List (List ℕ)) (j : ℕ) (i : Fin d) : ℕ :=
  (((rows[j]?).getD [])[i.val]?).getD 0

def recover (p : Size d s) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let rows := tables s (orbit (s*s) d β) R (Cached.fit d s zs)
  decode p (observations rows)

theorem table_length (s : ℕ) (b : Fin d → K) (R : K → K)
    (solve : (K → K) → Pair d s K) :
    (tables s b R solve).length = 2*s.log2 := by
  simp only [tables, List.length_map, List.length_range]

theorem observations_eq (s : ℕ) (b : Fin d → K) (R : K → K)
    (solve : (K → K) → Pair d s K) {j : ℕ} (hj : j < 2*s.log2)
    (i : Fin d) :
    observations (tables s b R solve) j i =
      Synthetic.read (solve (powerTable R j)).1 (-(b i ^ s)⁻¹) := by
  simp [observations, tables, orders, hj, i.isLt,
    Synthetic.read]

variable [CharP K 2]

omit [DecidableEq K] in
theorem rotated_table (p : Size d s) (hβ : β^((s*s)^d)=β)
    (hi : Function.Injective (orbit (s*s) d β)) (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hR : ∀ z ∈ Ω, R z = u*(1+β*z)^x) (j : ℕ) :
    ∀ z ∈ Ω, powerTable R j z =
      (actual (orbit (s*s) d β) (unpack (s*s) d (rot ((s*s)^d-1) x j)) (u^(2^j))).eval z := by
  apply Power.actual_value p (rot_lt (Power.period_pos p) _ _) hΩ
  intro z hz
  rw [powerTable, hR z hz, mul_pow, ← pow_mul, Nat.mul_comm x]
  exact congrArg (u^(2^j) * ·) (pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm
    (Power.period p hβ hi (hΩ _ hz)))

/-- The one-sided order estimate on the first component uses only
the forward polynomial identity, allowing a zero right component. -/
theorem upper_order (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (x : ℕ) (u : K)
    (hF : ∀ z ∈ omega (s*s) μ η c, (BinaryHermite.F b).eval z ^ (s*s) =
      (BinaryHermite.F b).eval z)
    (hR : ∀ z ∈ omega (s*s) μ η c, R z = (actual b (unpack (s*s) d x) u).eval z)
    {D A : K[X]} (hf : Fits d s (omega (s*s) μ η c) R D A) (i : Fin d) :
    (read (fun j => b j^s) D i+s-high s d x i)%s ≤ 4*d+4 := by
  have hw : leftPoly s x b D ≠ 0 := by
    intro hz
    have ht := hf.leftPoly_zero b x
    rw [hz, eval_zero] at ht
    exact zero_ne_one ht
  obtain ⟨hd, ha⟩ := hf.pair_degrees p b x u
  have he := (Mask.swap_values p M hη hc _ _).mp (hf.poly_value p b x u hF hR)
  have hc' : (c^s)^(s*s) = c^s := by rw [pow_right_comm, hc]
  rw [← Multiplicity.read_left p b hb hi x hw i]
  exact Mask.order p M hη hc' _ _ hw hd ha he _
    (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero s (hb i))))

/-- The chosen solution may be independent at every rotation. -/
theorem observations_spec (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hR : ∀ z ∈ omega (s*s) μ η c, R z = u*(1+β*z)^x)
    (solve : (K → K) → Pair d s K)
    (hsolve : ∀ j < 2*s.log2,
      Fits d s (omega (s*s) μ η c) (powerTable R j)
        (toPoly (solve (powerTable R j))).1 (toPoly (solve (powerTable R j))).2) :
    HighObservations s d x (observations (tables s (orbit (s*s) d β) R solve)) := by
  intro j hj i
  rw [observations_eq _ _ _ _ hj, Synthetic.read_eq _ _ (hsolve j hj).left_ne]
  have hΩ : ∀ z ∈ omega (s*s) μ η c, z^(s*s)=z := fun z hz => M.fixed z (Mask.mem_base hz)
  exact upper_order p M hη hc _ (Power.orbit_nz p hi) hi _ _
    (fun z hz => Power.F_fixed p hβ (hΩ z hz)) (rotated_table p hβ hi hΩ hR j)
    (hsolve j hj) i

/-- A complete alternative decoder with arbitrary nonzero common
multipliers and one affine solve for each binary offset modulo log₂ q. -/
theorem recover_correct (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (omega (s*s) μ η c) β ((s*s)^d-1)
      (recover p zs β) := by
  intro x hx u hu R hR
  have hΩ : ∀ z ∈ omega (s*s) μ η c, z^(s*s)=z := fun z hz => M.fixed z (Mask.mem_base hz)
  apply decode_eq p hx
  apply observations_spec p M hη hc hβ hi hR
  intro j _
  exact Cached.fit_spec hzs ⟨_, _, fits_true p _ _ _ (pow_ne_zero _ hu)
    (rotated_table p hβ hi hΩ hR j)⟩

end BinaryTwo.Rotation
