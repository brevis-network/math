import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Local steps for the two-coordinate strip obstruction. -/
namespace ECIdentity.AffineStrips

section Operator
variable {R : Type*} [CommRing R]

def shiftDiff (s : ℤ) (a : R) (F : ℤ → R) (k : ℤ) : R := F k - a * F (k - s)

theorem commute (s t : ℤ) (a b : R) (F : ℤ → R) :
    shiftDiff s a (shiftDiff t b F) = shiftDiff t b (shiftDiff s a F) := by
  funext k
  unfold shiftDiff
  rw [show k-s-t=k-t-s by abel]
  ring

theorem linear (s : ℤ) (a q : R) (F G : ℤ → R) :
    shiftDiff s a (fun k => q * F k - G k) =
    fun k => q * shiftDiff s a F k - shiftDiff s a G k := by
  funext k
  unfold shiftDiff
  ring

theorem support (s : ℤ) (a : R) (F : ℤ → R) (k : ℤ) (h : F k = 0) (ht : F (k-s) = 0) :
    shiftDiff s a F k = 0 := by simp [shiftDiff,h,ht]

theorem endpointIdentity [IsDomain R] (F U V : ℤ → R) (q a b : R) (hq : q ≠ 0)
    (s t k : ℤ) (geom : ∀ i, q * F i = U i - V i)
    (u : U k = a * U (k - s)) (ut : U (k-t) = a * U (k-t-s))
    (v : V k = b * V (k - t)) (vs : V (k-s) = b * V (k-s-t)) :
    shiftDiff s a (shiftDiff t b F) k = 0 := by
  have H : ∀ i, q * shiftDiff t b F i = shiftDiff t b U i - shiftDiff t b V i := by
    intro i
    unfold shiftDiff
    rw [mul_sub, geom, mul_left_comm q b, geom]
    ring
  have hv : shiftDiff t b V k = 0 := by exact sub_eq_zero.mpr v
  have hvs : shiftDiff t b V (k-s) = 0 := by exact sub_eq_zero.mpr vs
  apply mul_left_cancel₀ hq
  rw [mul_zero]
  unfold shiftDiff at *
  rw [mul_sub, H, mul_left_comm q a, H, hv, hvs]
  rw [u,ut, show k-t-s=k-s-t by abel]
  ring

theorem firstEdge (T k s : ℤ) (a : R) (F : ℤ → R) (hs : T ≤ s)
    (hk : k < T) (hx : F k = 1) (hz : ∀ i < 0, F i = 0) :
    shiftDiff s a F k = 1 := by
  have h := hz (k-s) (by omega)
  simp [shiftDiff,h,hx]

theorem staysZero (k s : ℤ) (a : R) (F : ℤ → R) (hs : 0 ≤ s)
    (hk : k < 0) (hz : ∀ i < 0, F i = 0) :
    shiftDiff s a F k = 0 := support _ _ _ _ (hz k hk) (hz _ (by omega))

end Operator

theorem shiftSize (s A T : ℝ) (lo : -(A/2) ≤ s-2*T) (hi : s-2*T ≤ A/2)
    (ha : A ≤ T) : T ≤ s ∧ s ≤ 3*T := by
  constructor <;> linarith

theorem residual (x y A R : ℝ) (hA : R ≤ A)
    (hx : -(A/2) ≤ x*R) (hx' : x*R ≤ A/2)
    (hy : -(R/2) ≤ y*R) (hy' : y*R ≤ R/2) :
    -A ≤ (x+y)*R ∧ (x+y)*R ≤ A := by
  constructor <;> linarith

theorem band (v w a b : ℝ) (near : -a ≤ v-b) (near' : v-b ≤ a)
    (move : -a ≤ b-w) (move' : b-w ≤ a) :
    -2*a ≤ v-w ∧ v-w ≤ 2*a := by
  constructor <;> linarith

theorem stripLength (lo hi x y A W : ℤ) (hA : A ≤ W)
    (hl : x-A ≤ lo) (hu : hi ≤ y+A) (hx : -W ≤ x) (hy : y ≤ W) :
    -2*W ≤ lo ∧ hi ≤ 2*W := by omega

theorem maxShift (T N W L : ℝ) (ht : 0 ≤ T) (hN : 0 ≤ N)
    (hh : T ≤ 2*W) (hl : 32*W*N < L) : 3*T*N < L := by
  linarith [mul_le_mul_of_nonneg_right hh hN, mul_nonneg ht hN]

theorem holes (M N T R : ℝ) (ht : 0 < T) (hyp : 32*M*N < R)
    (hm : 0 ≤ M) (hn : 0 ≤ N) : 16*M*N*T < R*T := by
  have h : 16*M*N < R := by linarith [mul_nonneg hm hn]
  exact mul_lt_mul_of_pos_right h ht

#print axioms commute
#print axioms linear
#print axioms support
#print axioms endpointIdentity
#print axioms firstEdge
#print axioms staysZero
#print axioms shiftSize
#print axioms residual
#print axioms band
#print axioms stripLength
#print axioms maxShift
#print axioms holes
end ECIdentity.AffineStrips
