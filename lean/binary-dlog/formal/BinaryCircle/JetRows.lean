import BinaryCircle.Jet
import BinaryCircle.PlaneRows

/-!
# Evaluation rows for plane sections

The r-th row is the coefficient of order r in the product of
the two projective pairs. For a point repeated n times, orders
0 through n-1 must vanish. In particular the coefficient of order
two is a Hasse coefficient and requires no division by two.
-/

namespace BinaryCircle.Plane

variable {G K : Type*} [Field K]

def segre (u v : K × K) : Row K :=
  ![u.1*v.1,u.1*v.2,u.2*v.1,u.2*v.2]

def Jet.row (u v : Jet K) : ℕ → Row K
  | 0 => segre u.value v.value
  | 1 => segre u.first v.value + segre u.value v.first
  | 2 => segre u.second v.value + segre u.first v.first + segre u.value v.second
  | 3 => segre u.third v.value + segre u.second v.first +
      segre u.first v.second + segre u.value v.third
  | _ => 0

def Covers.row (D : Covers G K) (P : G) : ℕ → Row K :=
  Jet.row (D.left.jet P) (D.right.jet P)

theorem hit_add (B : Raw K) (r s : Row K) : hit B (r+s) = hit B r + hit B s := by
  simp only [hit,Pi.add_apply]
  ring

theorem hit_scale (B : Raw K) (a : K) (r : Row K) : hit (B.scale a) r = a * hit B r := by
  simp only [hit,Raw.scale]
  ring

theorem hit_segre (B : Raw K) (u v : K × K) :
    hit B (segre u v) = B.e*(u.1*v.1) + B.t*(u.1*v.2) + B.u*(u.2*v.1) + B.f*(u.2*v.2) :=
  rfl

/-- Direction evaluation agrees with the homogeneous test, including
either or both coordinates at infinity. -/
theorem hit_segre_iff [DecidableEq K] (B : Raw K) {u v : K × K} (hu : u ≠ 0) (hv : v ≠ 0) :
    hit B (segre u v) = 0 ↔ B.eval (direction u) (direction v) = 0 := by
  rw [hit_segre,direction,direction]
  by_cases hu₂ : u.2 = 0
  · have hu₁ : u.1 ≠ 0 := fun h => hu (Prod.ext h hu₂)
    rw [if_pos hu₂]
    by_cases hv₂ : v.2 = 0
    · have hv₁ : v.1 ≠ 0 := fun h => hv (Prod.ext h hv₂)
      simp [hv₂,hu₂,hu₁,hv₁,Raw.eval]
    rw [if_neg hv₂,Raw.eval]
    refine Iff.trans ?_ (mul_eq_zero_iff_left (mul_ne_zero hu₁ hv₂))
    apply iff_of_eq
    congr 1
    rw [hu₂]
    field_simp
    ring
  rw [if_neg hu₂]
  by_cases hv₂ : v.2 = 0
  · have hv₁ : v.1 ≠ 0 := fun h => hv (Prod.ext h hv₂)
    rw [if_pos hv₂,Raw.eval]
    refine Iff.trans ?_ (mul_eq_zero_iff_left (mul_ne_zero hu₂ hv₁))
    apply iff_of_eq
    congr 1
    rw [hv₂]
    field_simp
    ring
  rw [if_neg hv₂,Raw.eval]
  refine Iff.trans ?_ (mul_eq_zero_iff_left (mul_ne_zero hu₂ hv₂))
  apply iff_of_eq
  congr 1
  field_simp

namespace Covers

variable (D : Covers G K)

/-- Vanishing on the indicated effective divisor, including its
multiplicities. Only the first four coefficients are used for degree four. -/
def Vanishes [DecidableEq G] (B : Raw K) (S : Multiset G) : Prop :=
  ∀ P n, n < S.count P → hit B (D.row P n) = 0

theorem Vanishes.scale [DecidableEq G] {D : Covers G K} {B : Raw K} {S : Multiset G}
    (h : D.Vanishes B S) (a : K) : D.Vanishes (B.scale a) S := by
  intro P n hn
  rw [hit_scale,h P n hn,mul_zero]

theorem row_zero [DecidableEq K] (B : Raw K) (P : G) :
    hit B (D.row P 0) = 0 ↔ B.eval (direction (D.left.jet P).value)
      (direction (D.right.jet P).value) = 0 :=
  hit_segre_iff B (D.left.nz P) (D.right.nz P)

/-- The plane factors into a linear condition on each ruling. -/
def probe (u v : K × K) : Raw K :=
  ⟨u.2*v.2,-u.2*v.1,-u.1*v.2,u.1*v.1⟩

theorem probe_segre (u v x y : K × K) :
    hit (probe u v) (segre x y) = detPair u x * detPair v y := by
  rw [hit_segre]
  simp only [probe,detPair]
  ring

theorem probe_zero (u v : K × K) (P : G) :
    hit (probe u v) (D.row P 0) =
      detPair u (D.left.jet P).value * detPair v (D.right.jet P).value :=
  probe_segre _ _ _ _

theorem probe_first (u v : K × K) (P : G) :
    hit (probe u v) (D.row P 1) =
      detPair u (D.left.jet P).first * detPair v (D.right.jet P).value +
      detPair u (D.left.jet P).value * detPair v (D.right.jet P).first := by
  rw [row,Jet.row,hit_add,probe_segre,probe_segre]

theorem probe_second (u v : K × K) (P : G) :
    hit (probe u v) (D.row P 2) =
      detPair u (D.left.jet P).second * detPair v (D.right.jet P).value +
      detPair u (D.left.jet P).first * detPair v (D.right.jet P).first +
      detPair u (D.left.jet P).value * detPair v (D.right.jet P).second := by
  rw [row,Jet.row,hit_add,hit_add,probe_segre,probe_segre,probe_segre]

end Covers

end BinaryCircle.Plane
