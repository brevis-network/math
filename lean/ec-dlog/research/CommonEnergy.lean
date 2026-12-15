import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On an axis with fixed w we use the actual integer power of t.
    In the last step a single residual is distributed among four slots. -/
namespace ECIdentity.CommonEnergy

def T (z : ℤ) := z*(z-1)/2

theorem twice (z : ℤ) : 2*T z=z*(z-1) := by
  unfold T
  have h : 2 ∣ z*(z-1) := by
    rcases Int.even_or_odd z with ⟨q,eq⟩|⟨q,eq⟩
    · exact dvd_mul_of_dvd_left (show 2∣z from ⟨q,by omega⟩) _
    · exact dvd_mul_of_dvd_right (show 2∣(z-1) from ⟨q,by omega⟩) _
  exact Int.mul_ediv_cancel' h

theorem triangular_nonneg (z : ℤ) : 0≤T z := by
  rcases le_or_gt z 0 with h|h
  · nlinarith [twice z]
  · nlinarith [twice z]

theorem odd_square (z : ℤ) : z^2%2=z%2 := by
  have h : z^2-z=2*T z := by rw [twice]; ring
  omega

theorem lift_odd (z : ℤ) (h : z%2=1) : ∃ j : ℤ, 8*T j+1=z^2 := by
  let j := (z+1)/2
  have hj : z=2*j-1 := by unfold j; omega
  refine ⟨j,?_⟩
  rw [hj]
  linear_combination 4 * twice j

theorem hadamard (a b c d : ℤ) :
    (a+b+c+d)^2+(a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2=
    4*(a^2+b^2+c^2+d^2) := by ring

theorem four_triangles (s : ℤ) (hs : 0≤s) :
    ∃ i j k l : ℤ, T i+T j+T k+T l=s := by
  obtain ⟨x,y,z,w,h⟩ := Nat.sum_four_squares (2*s+1).toNat
  have h' : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2+(w:ℤ)^2=2*s+1 := by
    have he := congrArg (fun n : ℕ => (n:ℤ)) h
    dsimp at he
    omega
  generalize (x:ℤ)=a, (y:ℤ)=b, (z:ℤ)=c, (w:ℤ)=d at h'
  have ha := odd_square a
  have hb := odd_square b
  have hc := odd_square c
  have hd := odd_square d
  obtain ⟨i,hi⟩ := lift_odd (a+b+c+d) (by omega)
  obtain ⟨j,hj⟩ := lift_odd (a+b-c-d) (by omega)
  obtain ⟨k,hk⟩ := lift_odd (a-b+c-d) (by omega)
  obtain ⟨l,hl⟩ := lift_odd (a-b-c+d) (by omega)
  refine ⟨i,j,k,l,?_⟩
  linarith only [hadamard a b c d,hi,hj,hk,hl,h']

def base (i k : ℤ) := T i - T (k+1)
def energy (i k j : ℤ) := T i + T (j+1) + j*k

theorem split (i k j : ℤ) : energy i k j = base i k + T (j+k+1) := by
  unfold energy base
  have h := twice (j+k+1)
  linarith only [twice (k+1),twice (j+1),h]

theorem choose_slot (i k z : ℤ) : energy i k (z-k-1)=base i k + T z := by
  rw [split,show z-k-1+k+1=z by ring]

theorem square_base (b w i : ℤ) :
    8*base i (w-b*i)*(b^2-1)=(2*w-b+1)^2-
    ((b^2-1)*(2*i-1)-b*(2*w-b+1))^2 := by
  unfold base
  linear_combination 4*(b^2-1)*(twice i) - 4*(b^2-1)*(twice (w-b*i+1))

theorem gap (b w i e : ℤ) (hb : 2≤b)
    (he : (2*w-b+1)^2≤(8*e+1)*(b^2-1)) : base i (w-b*i)≤e := by
  have hd : 0<b^2-1 := by nlinarith
  have ht : 8*base i (w-b*i)≤8*e+1 := by
    apply le_of_mul_le_mul_right _ hd
    rw [square_base]
    exact le_trans (sub_le_self _ (sq_nonneg _)) he
  omega

theorem gap_sum {α : Type} (U : Finset α) (b w i e : α → ℤ)
    (hb : ∀ a∈U, 2≤b a)
    (he : ∀ a∈U, (2*w a-b a+1)^2≤(8*e a+1)*((b a)^2-1)) :
    0≤(∑ a∈U, e a) - ∑ a∈U, base (i a) (w a-b a*i a) := by
  exact sub_nonneg.mpr (Finset.sum_le_sum fun a ha =>
    gap (b a) (w a) (i a) (e a) (hb a ha) (he a ha))

theorem four_slots (i k : Fin 4 → ℤ) (v : ℤ) (hv : (∑ a, base (i a) (k a)) ≤ v) :
    ∃ j : Fin 4 → ℤ, (∑ a, energy (i a) (k a) (j a)) = v := by
  obtain ⟨w,x,y,z,h⟩ := four_triangles (v-∑ a, base (i a) (k a)) (sub_nonneg.mpr hv)
  let f : Fin 4 → ℤ := ![w,x,y,z]
  refine ⟨fun a => f a - k a - 1,?_⟩
  simp only [choose_slot, Finset.sum_add_distrib]
  have hf : ∑ a, T (f a)=v-∑ a, base (i a) (k a) := by
    rw [Fin.sum_univ_four]
    exact h
  omega

theorem increment (m u : ℤ) : T (-m+u)=T (m+1)-m*u+T u := by
  linarith only [twice (-m+u),twice (m+1),twice u]

theorem negative_side (b m r u j : ℤ)
    (hb : 0≤b) (hm : 4*m≤b) (hr : 8*r≤5*b)
    (hu : 1≤u) (hj : j≤-1) :
    b ≤ 8*(energy (-m+u) (r-b*u) j-T (m+1)) := by
  have hbu : b≤b*u := by nlinarith
  have hk : j*(r-b*u)≥b*u-r := by
    nlinarith only [mul_nonneg (show 0≤-1-j by omega) (show 0≤b*u-r by omega)]
  have hmu : 3*b≤4*(b*u-m*u) := by nlinarith
  unfold energy
  rw [increment]
  linarith only [hk,hmu,hr,triangular_nonneg u,triangular_nonneg (j+1)]

theorem positive_side (m u k j : ℤ) :
    m*u+k*j ≤ energy (-m-u) k j-T (m+1) := by
  unfold energy
  rw [show -m-u=-m+(-u) by ring,increment]
  nlinarith only [triangular_nonneg (-u),triangular_nonneg (j+1)]

theorem force_diagonal (d x y : ℤ) (hd : 0<d) (h : d*x=d*y) : x=y :=
  mul_left_cancel₀ hd.ne' h

theorem orbit_obstruction {α : Type} (S : Finset α) (v m : α → ℤ) (p : ℤ)
    (h : ¬p ∣ ∑ x∈S, m x*v x)
    (horbit : ∀ x∈S, m x=1 ∨ p∣m x) :
    ∃ x∈S, m x=1 ∧ ¬p∣v x := by
  by_contra! hx
  apply h
  refine Finset.dvd_sum fun x hxS => ?_
  rcases horbit x hxS with hh|hh
  · exact dvd_mul_of_dvd_right (hx x hxS hh) _
  · exact dvd_mul_of_dvd_left hh _

#print axioms orbit_obstruction
#print axioms twice
#print axioms triangular_nonneg
#print axioms odd_square
#print axioms lift_odd
#print axioms hadamard
#print axioms four_triangles
#print axioms split
#print axioms choose_slot
#print axioms square_base
#print axioms gap
#print axioms gap_sum
#print axioms four_slots
#print axioms increment
#print axioms negative_side
#print axioms positive_side
#print axioms force_diagonal
end ECIdentity.CommonEnergy
