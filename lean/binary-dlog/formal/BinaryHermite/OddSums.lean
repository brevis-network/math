import BinaryHermite.OddRectangle
import BinaryCircle.Spherical

/-!
# The odd comparison inputs from local dimension counts

The character is only assumed to be nontrivial at the marked point,
with a unit difference from one. For the degree-two calculation we
use the sum of the local dimension weights at each norm-fiber label.
For rational modifications we use the unique exceptional direction
for that label. This yields both the eigenvalue on the spherical
support and annihilation by the reverse rows.
-/

namespace BinaryHermite.OddHecke

open BinaryCircle BinaryHecke Matrix

variable {R Γ X E H F I Y : Type*} [CommRing R] [AddCommGroup Γ] [Fintype Γ]
  [DecidableEq Γ] [DecidableEq X] [DecidableEq E] [Fintype H]
  {q : ℕ} {u : Rˣ}

/-- On the norm fiber, all dimensions coincide except at one
direction where the dimension increases by one. -/
def Rational (q : ℕ) (σ : Γ →+ Γ) (δ : Γ) (W : Fin (q+1) → Γ → ℕ) : Prop :=
  ∀ t ∈ normFiber σ δ, ∃ (r : ℕ) (i : Fin (q+1)),
    W i t = r+1 ∧ ∀ j, j ≠ i → W j t = r

theorem Rational.zero {σ : Γ →+ Γ} {δ : Γ} {W : Fin (q+1) → Γ → ℕ}
    (hr : Rational q σ δ W) {χ : Γ → Rˣ} (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0) :
    ∑ i, phi (q:R) χ σ δ (W i) = 0 := by
  refine rational_operator q χ σ δ Finset.univ W hz (by simp) ?_
  intro t ht
  obtain ⟨r,i,hi,hj⟩ := hr t ht
  exact ⟨r,i,Finset.mem_univ _,hi,fun j _ => hj j⟩

namespace Sphere

variable (D : Sphere Γ X q u)

/-- The local degree-two dimension identity implies the eigen-equation
at each spherical source where the value is nonzero. -/
def flagsOfCounts (σ : Γ →+ Γ) (A : Γ) (ha : σ A = -A)
    (hm : D.η A = u^2 ∨ (D.η A)⁻¹ = u^2) (hu : IsUnit (u.val^2-1))
    (w : E → R) (src : E → X) (flip : E ≃ E) (hf : Function.Involutive flip)
    (hw : ∀ e, w (flip e) = w e) (hc : Fintype.card H = q^2+1)
    (hdir : ∀ x, D.F x ≠ 0 → ∃ r : H → E, (∀ j, src (r j) = x) ∧
      (∀ e, src e = x → w e = ((Finset.univ.filter fun i => r i = e).card:R) * D.b x) ∧
      ∃ (δ : Γ) (m : Γ → ℕ) (W : H → Γ → ℕ),
        D.F x = phi (q:R) D.η σ δ m ∧
        (∀ i, D.F (src (flip (r i))) = phi (q:R) D.η σ δ (W i)) ∧
        ∀ t ∈ normFiber σ δ, ∑ i, f (q:R) (W i t) =
          (q:R)+1 - q * (f (q:R) (m (t+A)) + f (q:R) (m (t-A)))) :
    Flags Γ X E H q u where
  data := D
  w := w
  src := src
  flip := flip
  σ := fun _ => -1
  invol := hf
  inv_weight := hw
  inv_sign _ := rfl
  sign_sq _ := by ring
  card := hc
  fibers x hx := by
    obtain ⟨r,hs,hw',δ,m,W,hx',hW,hcount⟩ := hdir x hx
    have hz := zero_sum D.η D.add σ ha (marked_unit hm hu) δ
    refine ⟨r,hs,hw',?_⟩
    simp only [neg_one_mul,hW,Finset.sum_neg_distrib,hx']
    exact double_operator q D.η σ δ Finset.univ W m A u D.add ha hm hz hcount

end Sphere

namespace Flags

variable [Fintype E] (P : Flags Γ X E H q u)

/-- One pointwise row of the flag difference is a sum of two
spherical values. Unobserved rows are represented by an empty tag. -/
def RationalRow (σ : Γ →+ Γ) (route : Fin (q+1) → Option E) : Prop :=
  ∃ (δ δ' : Γ) (U V : Fin (q+1) → Γ → ℕ),
    Rational q σ δ U ∧ Rational q σ δ' V ∧
    ∀ i, (route i).elim 0 P.old =
      phi (q:R) P.data.η σ δ (U i) + phi (q:R) P.data.η σ δ' (V i)

omit [Fintype E] in
theorem row_zero {σ : Γ →+ Γ} {A : Γ} (ha : σ A = -A)
    (hm : P.data.η A = u^2 ∨ (P.data.η A)⁻¹ = u^2) (hu : IsUnit (u.val^2-1))
    {route : Fin (q+1) → Option E} (hd : P.RationalRow σ route) :
    ∑ i, (route i).elim 0 P.old = 0 := by
  obtain ⟨δ,δ',U,V,hr,hr',he⟩ := hd
  have hz := zero_sum P.data.η P.data.add σ ha (marked_unit hm hu)
  simp only [he,Finset.sum_add_distrib,hr.zero (hz δ),hr'.zero (hz δ'),zero_add]

/-- A reverse matrix row may combine directions from several twists
with arbitrary scalar weights. The dimension condition is pointwise
on each list of directions. -/
def rowsOfCounts (σ : Γ →+ Γ) (A : Γ) (ha : σ A = -A)
    (hm : P.data.η A = u^2 ∨ (P.data.η A)⁻¹ = u^2) (hu : IsUnit (u.val^2-1))
    (M : I → Matrix E F R) (N : I → Matrix F E R) (b : F → R)
    (hbal : ∀ i e g, P.w e * M i e g = b g * N i g e)
    (hcomm : ∀ i j, N i * M j = N j * M i)
    (hdir : ∀ i g, ∃ (S : Finset Y) (c : Y → R) (r : Y → Fin (q+1) → Option E),
      (∀ v : E → R, (N i *ᵥ v) g = ∑ y ∈ S, c y * ∑ j, (r y j).elim 0 v) ∧
      ∀ y ∈ S, P.RationalRow σ (r y)) :
    BinaryHermite.OddHecke.Rows P M where
  b := b
  back := N
  balance := hbal
  commute := hcomm
  kill i := by
    funext g
    obtain ⟨S,c,r,hv,hc⟩ := hdir i g
    rw [hv,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro y hy
    rw [P.row_zero ha hm hu (hc y hy),mul_zero]

end Flags
end BinaryHermite.OddHecke
