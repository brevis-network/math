import BinaryTwo.MixedRotation
import BinaryTwo.Recover

/-!
# Recovery from the even rotations of the supplied power table

The cache contains one pair of integer vectors for each solve. It is
filled before the integer scan, so reusing a multiplicity in two adjacent
observations requires no new linear system. Every solve uses only a
particular solution.
-/

namespace BinaryTwo.Mixed

open Rotation
open BinaryHermite (UnitsAt)
open BinaryHermite.Power (orbit)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ} {μ : Finset K}
  {η c β : K} {zs : List K}

/-- Both multiplicity vectors, indexed by the even rotations. -/
abbrev Cache (d s : ℕ) := Vector (Vector ℕ d × Vector ℕ d) (width s)

def highAt (W : Cache d s) (j : Fin (width s)) (i : Fin d) : ℕ :=
  (W[j.val].1)[i.val]

def lowAt (W : Cache d s) (j : Fin (width s)) (i : Fin d) : ℕ :=
  (W[j.val].2)[i.val]

/-- Rotate the scaled power table by 2j binary places. -/
def rotated (R : K → K) (j : ℕ) (z : K) : K := R z ^ (2 ^ (2*j))

def collect (d s : ℕ) (zs : List K) (β : K) (R : K → K) : Cache d s :=
  let b := orbit (s*s) d β
  Vector.ofFn fun j : Fin (width s) =>
    let w := probe b s zs (rotated R j.val)
    (Vector.ofFn w.1, Vector.ofFn w.2)

/-- A decoder using exactly ⌈(log₂ s)/2⌉ input tables,
without computing a generating list for any solution space. -/
def recover (p : Size d s) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let W := collect d s zs β R
  decode p (highAt W) (lowAt W)

theorem highAt_collect (zs : List K) (β : K) (R : K → K) (j : Fin (width s)) :
    highAt (collect d s zs β R) j =
      (probe (orbit (s*s) d β) s zs (rotated R j.val)).1 := by
  funext i
  simp only [highAt, collect, Vector.getElem_ofFn]

theorem lowAt_collect (zs : List K) (β : K) (R : K → K) (j : Fin (width s)) :
    lowAt (collect d s zs β R) j =
      (probe (orbit (s*s) d β) s zs (rotated R j.val)).2 := by
  funext i
  simp only [lowAt, collect, Vector.getElem_ofFn]

variable [CharP K 2]

omit [DecidableEq K] in
theorem rotated_table (p : Size d s)
    (hβ : β^((s*s)^d) = β) (hi : Function.Injective (orbit (s*s) d β))
    {u z : K} {R : K → K} {x : ℕ}
    (hz : z^(s*s) = z) (hr : R z = u * (1+β*z)^x) (j : ℕ) :
    rotated R j z = u^(2^(2*j)) * (1+β*z)^(rot ((s*s)^d-1) x (2*j)) := by
  rw [rotated, hr, mul_pow, ← pow_mul, Nat.mul_comm x, rot]
  exact congrArg (u^(2^(2*j)) * ·)
    (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (Power.period p hβ hi hz)).symm

/-- The unknown common multiplier is automatically rotated along with
the inputs. -/
theorem recover_correct (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s) = c)
    (hβ : β^((s*s)^d) = β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (omega (s*s) μ η c) β ((s*s)^d-1)
      (recover p zs β) := by
  intro x hx u hu R hR
  apply decode_correct p hx
  intro j
  rw [highAt_collect, lowAt_collect]
  have hΩ : ∀ z ∈ omega (s*s) μ η c, z^(s*s) = z :=
    fun z hz => M.fixed z (Mask.mem_base hz)
  have hr : ∀ z ∈ omega (s*s) μ η c, rotated R j.val z =
      u^(2^(2*j.val)) * (1+β*z)^(rot ((s*s)^d-1) x (2*j.val)) :=
    fun z hz => rotated_table p hβ hi (hΩ z hz) (hR z hz) _
  have he := Power.actual_value p (rot_lt (Nat.zero_lt_of_lt hx) _ _) hΩ hr
  exact probe_spec p (orbit (s*s) d β) (Power.orbit_nz p hi) hi _ _ (pow_ne_zero _ hu)
    (Mask.omega_card p M hη hc) hΩ (fun z hz => Power.F_fixed p hβ (hΩ z hz))
    he (Mask.bound p M hη hc) hzs

end BinaryTwo.Mixed
