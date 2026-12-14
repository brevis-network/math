import BinaryHecke.CocycleBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# An explicit integral realization of two-dimensional traces

A distinguished group element with two separated eigenvalues gives a
rank-one projector. Its two diagonal matrix coefficients and the traces
of products with a second test element determine a normalized matrix
for every group element. We work inside the given overring and do not
need a choice of simultaneous eigenvectors in its field factors.
-/

namespace BinaryHecke.TraceLift

open BinaryHecke.Cocycle

section Projector

variable {R : Type*} [CommRing R]

/-- A rank-one projector, specified by trace and determinant. -/
structure RankOne (P : M R) : Prop where
  tr : P.trace = 1
  det : P.det = 0

/-- Scalar matrix coefficient attached to the first eigenspace. -/
def x (P A : M R) := (P*A).trace

/-- The product of the upper-right coordinate of A and lower-left
coordinate of B, before normalizing the change of basis. -/
def cross (P A B : M R) := x P (A * B) - x P A * x P B

theorem projector {A : M R} {α β z : R} (ht : A.trace = α+β) (hd : A.det = α*β)
    (hz : (α-β)*z=1) : RankOne (z • (A - β • 1)) := by
  constructor
  · rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
      Fintype.card_fin,smul_eq_mul,smul_eq_mul,ht]
    push_cast
    linear_combination hz
  · rw [Matrix.det_smul]
    have h : (A - β • 1).det = 0 := by
      rw [Matrix.det_fin_two] at hd ⊢
      rw [Matrix.trace_fin_two] at ht
      simp
      grind
    rw [h,mul_zero]

namespace RankOne

variable {P : M R}

theorem other (h : RankOne P) : RankOne (1-P) := by
  constructor
  · rw [Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,h.tr]
    push_cast
    ring
  · obtain ⟨ht,hd⟩ := h
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd ⊢
    simp
    grind

theorem squeeze (h : RankOne P) (A : M R) : P*A*P = x P A • P := by
  have := h.det
  rw [Matrix.det_fin_two] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [x,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul] <;> simp <;> grind

theorem idem (h : RankOne P) : P * P = P := by
  simpa only [x,mul_one,h.tr,one_smul] using h.squeeze 1

theorem x_one (h : RankOne P) : x P 1 = 1 := by rw [x,mul_one,h.tr]

theorem cross_formula (h : RankOne P) (A B : M R) :
    cross P A B = (P*A*(1-P)*B).trace := by
  rw [mul_sub,mul_one,sub_mul,h.squeeze,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,mul_assoc]
  rfl

theorem cross_flip (h : RankOne P) (A B : M R) :
    cross P A B = cross (1-P) B A := by
  rw [h.cross_formula,h.other.cross_formula,sub_sub_cancel]
  rw [mul_assoc (P*A),Matrix.trace_mul_comm,mul_assoc ((1-P)*B)]

theorem cross_squeeze (h : RankOne P) (A B : M R) :
    P*A*(1-P)*B*P = cross P A B • P := by
  have he : x P (A*(1-P)*B) = cross P A B := by
    rw [x,h.cross_formula]; simp [mul_assoc]
  rw [← he,← h.squeeze]
  simp only [mul_assoc]

/-- Rank-one factorization of the mixed coefficient. -/
theorem cross_mul (h : RankOne P) (A B C D : M R) :
    cross P A B * cross P C D = cross P C B * cross P A D := by
  have hc := h.other.cross_squeeze B C
  rw [sub_sub_cancel,← h.cross_flip] at hc
  calc
    _ = (P*A*(1-P)*B*P*C*(1-P)*D).trace := by
      rw [h.cross_squeeze, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, ← h.cross_formula]
    _ = (P*A*((1-P)*B*P*C*(1-P))*D).trace := by simp only [mul_assoc]
    _ = _ := by
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        ← h.cross_formula]

/-- Project a product to its off-diagonal block. -/
theorem offdiag (h : RankOne P) (A B : M R) :
    P*(A*B)*(1-P) =
      x P A • (P*B*(1-P)) + x (1-P) B • (P*A*(1-P)) := by
  calc
    _ = P*A*(P+(1-P))*B*(1-P) := by rw [add_sub_cancel,mul_one,mul_assoc P A B]
    _ = P*A*P*B*(1-P) + P*A*((1-P)*B*(1-P)) := by
      rw [mul_add,add_mul,add_mul]
      simp only [mul_assoc]
    _ = _ := by rw [h.squeeze,h.other.squeeze, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]

theorem cross_left (h : RankOne P) (A B C : M R) :
    cross P (A*B) C = x P A * cross P B C + x (1-P) B * cross P A C := by
  rw [h.cross_formula,h.offdiag, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← h.cross_formula, ← h.cross_formula]

theorem cross_right (h : RankOne P) (A B C : M R) :
    cross P A (B*C) = x (1-P) B * cross P A C + x P C * cross P A B := by
  rw [h.cross_flip,h.other.cross_left,sub_sub_cancel,← h.cross_flip,← h.cross_flip]

theorem diagonal_prod (P A B : M R) :
    x P (A*B) = x P A * x P B + cross P A B := by
  rw [cross,add_sub_cancel]

theorem det_by_cross (h : RankOne P) (A : M R) :
    x P A * x (1-P) A - cross P A A = A.det := by
  have ht := h.tr
  simp only [cross,x,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.sub_apply,Matrix.det_fin_two] at ht ⊢
  simp
  grind

end RankOne

/-- Normalize the upper-right entry of the test element S to be one. -/
def normalized (P S : M R) (r : R) (A : M R) : M R :=
  !![x P A, cross P A S * r; cross P S A, x (1-P) A]

variable {P S : M R} {r : R}

theorem normalized_one (h : RankOne P) (S : M R) (r : R) :
    normalized P S r 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalized,cross,h.x_one,h.other.x_one]

theorem mixed_prod (h : RankOne P) (hr : cross P S S * r = 1) (A B : M R) :
    cross P A S * r * cross P S B = cross P A B := by
  rw [mul_right_comm,h.cross_mul,mul_right_comm,hr,one_mul]

theorem normalized_mul (h : RankOne P) (hr : cross P S S * r = 1) (A B : M R) :
    normalized P S r (A*B) = normalized P S r A * normalized P S r B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [normalized] 
  · rw [mixed_prod h hr,RankOne.diagonal_prod]
  · rw [h.cross_left]; ring
  · rw [h.cross_right]; ring
  · rw [mul_comm (cross P S A), mixed_prod h hr,RankOne.diagonal_prod,
      ← h.cross_flip, add_comm]

theorem normalized_trace (P S : M R) (r : R) (A : M R) :
    (normalized P S r A).trace = A.trace := by
  rw [Matrix.trace_fin_two]
  simp [normalized,x,sub_mul,Matrix.trace_sub]

theorem normalized_det (h : RankOne P) (hr : cross P S S * r = 1) (A : M R) :
    (normalized P S r A).det = A.det := by
  rw [Matrix.det_fin_two]
  simp [normalized,mixed_prod h hr,h.det_by_cross]

end Projector

section Descent

variable {G T S : Type*} [Group G] [CommRing T] [CommRing S]

/-- Input to the matrix construction. The two test elements are h and s,
α and β are the selected roots at h, and z and r are normalization scalars. -/
structure Data (G T : Type*) where
  t : G → T
  h : G
  s : G
  α : T
  β : T
  z : T
  r : T

namespace Data

variable (d : Data G T)

def first (g : G) := d.z * (d.t (d.h*g) - d.β*d.t g)

def mixed (g h : G) := d.first (g*h) - d.first g * d.first h

def mat (g : G) : M T :=
  !![d.first g, d.mixed g d.s * d.r; d.mixed d.s g, d.t g - d.first g]

/-- Scalar conditions in T, including the two unit identities. -/
structure Valid : Prop where
  roots : d.t d.h = d.α+d.β
  inv_delta : (d.α-d.β)*d.z = 1
  inv_mixed : d.mixed d.s d.s * d.r = 1

/-- Image of the eigenprojector in the overring. -/
def eig (ι : T →+* S) (π : G →* (M S)ˣ) : M S :=
  ι d.z • ((π d.h).val - ι d.β • 1)

theorem first_map (ι : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, ι (d.t g) = (π g).val.trace) (g : G) :
    ι (d.first g) = x (d.eig ι π) (π g).val := by
  rw [first,x,eig,Matrix.smul_mul,sub_mul,Matrix.smul_mul,one_mul,
    Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    map_mul,map_sub,map_mul,ht,ht,map_mul,Units.val_mul]

theorem mixed_map (ι : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, ι (d.t g) = (π g).val.trace) (g h : G) :
    ι (d.mixed g h) = cross (d.eig ι π) (π g).val (π h).val := by
  rw [mixed,cross,map_sub,map_mul,d.first_map ι π ht,d.first_map ι π ht,
    d.first_map ι π ht,map_mul,Units.val_mul]

theorem mat_map (ι : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, ι (d.t g) = (π g).val.trace) (g : G) :
    ι.mapMatrix (d.mat g) =
      normalized (d.eig ι π) (π d.s).val (ι d.r) (π g).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,normalized,d.first_map ι π ht,d.mixed_map ι π ht,ht]
  rw [x,x,sub_mul,one_mul,Matrix.trace_sub]

theorem mat_trace (g : G) : (d.mat g).trace = d.t g := by
  rw [Matrix.trace_fin_two]
  simp [mat]

variable {d}

theorem Valid.rank (h : d.Valid) (ι : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, ι (d.t g) = (π g).val.trace) (hd : ι (d.α*d.β) = (π d.h).val.det) :
    RankOne (d.eig ι π) := by
  apply projector
  · rw [← ht,h.roots,map_add]
  · rw [← hd,map_mul]
  · rw [← map_sub,← map_mul,h.inv_delta,map_one]

theorem Valid.scalar (h : d.Valid) (ι : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, ι (d.t g) = (π g).val.trace) :
    cross (d.eig ι π) (π d.s).val (π d.s).val * ι d.r = 1 := by
  rw [← d.mixed_map ι π ht,← map_mul,h.inv_mixed,map_one]

/-- The matrix values descend to T. It suffices to know the traces and
one two-eigenvalue characteristic polynomial over T. -/
theorem Valid.realize (h : d.Valid) (ι : T →+* S) (hi : Function.Injective ι)
    (π : G →* (M S)ˣ) (ht : ∀ g, ι (d.t g) = (π g).val.trace)
    (hd : ι (d.α*d.β) = (π d.h).val.det) :
    ∃ ρ : G →* (M T)ˣ, (∀ g, (ρ g).val = d.mat g) ∧
      (∀ g, (ρ g).val.trace = d.t g) ∧ (∀ g, ι (ρ g).val.det = (π g).val.det) := by
  have hi' : Function.Injective (ι.mapMatrix : M T →+* M S) := by
    intro A B he
    ext i j
    exact hi (congrArg (fun C : M S => C i j) he)
  have hP := h.rank ι π ht hd
  have hc := h.scalar ι π ht
  have ho : d.mat 1 = 1 := by
    apply hi'
    rw [d.mat_map ι π ht,map_one π,Units.val_one,normalized_one hP,map_one]
  have hm (g k : G) : d.mat (g*k) = d.mat g * d.mat k := by
    apply hi'
    rw [map_mul,d.mat_map ι π ht,d.mat_map ι π ht,d.mat_map ι π ht,
      map_mul π,Units.val_mul,normalized_mul hP hc]
  let φ : G →* M T := ⟨⟨d.mat,ho⟩,hm⟩
  refine ⟨φ.toHomUnits,fun g => rfl,d.mat_trace,?_⟩
  intro g
  change ι (d.mat g).det = (π g).val.det
  rw [RingHom.map_det,d.mat_map ι π ht,normalized_det hP hc]

/-- If the specialized first test element is diagonal, the first
matrix coefficient is exactly the upper-left entry. -/
theorem first_special (σ : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, σ (d.t g) = (π g).val.trace)
    (hz : (d.α-d.β)*d.z=1) {u : Sˣ}
    (hh : (π d.h).val = diag u) (ha : σ d.α = u.val)
    (hb : σ d.β = (u⁻¹).val) (g : G) :
    σ (d.first g) = (π g).val 0 0 := by
  have he := congrArg σ hz
  rw [map_mul,map_sub,ha,hb,map_one] at he
  rw [first,map_mul,map_sub,map_mul σ,ht,ht,hb,map_mul π,Units.val_mul,hh]
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [diag]
  grind

theorem mixed_special (σ : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, σ (d.t g) = (π g).val.trace)
    (hz : (d.α-d.β)*d.z=1) {u : Sˣ}
    (hh : (π d.h).val = diag u) (ha : σ d.α = u.val)
    (hb : σ d.β = (u⁻¹).val) (g h : G) :
    σ (d.mixed g h) = (π g).val 0 1 * (π h).val 1 0 := by
  have hf := first_special σ π ht hz hh ha hb
  rw [mixed,map_sub,map_mul,hf,hf,hf,map_mul π,Units.val_mul,Matrix.mul_apply,
      Fin.sum_univ_two,add_sub_cancel_left]

theorem Valid.special (h : d.Valid) (σ : T →+* S) (π : G →* (M S)ˣ)
    (ht : ∀ g, σ (d.t g) = (π g).val.trace) {u : Sˣ}
    (hh : (π d.h).val = diag u) (hs : (π d.s).val = swap S)
    (ha : σ d.α = u.val) (hb : σ d.β = (u⁻¹).val) (g : G) :
    (d.mat g).map σ = (π g).val := by
  have hf := first_special σ π ht h.inv_delta hh ha hb
  have hm := mixed_special σ π ht h.inv_delta hh ha hb
  have hr : σ d.r = 1 := by
    have he := congrArg σ h.inv_mixed
    rw [map_mul,hm,hs,map_one] at he
    simpa [swap] using he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,hf,hm,ht,hs,swap,hr,Matrix.trace_fin_two]

end Data

variable {A : Type*} [CommRing A]

/-- Explicit descent and specialization. The overring S can be a product
of coefficient fields. The specialization is only required to reflect
units. The two separated roots α and β in T are supplied by the caller. -/
theorem realize (ι : T →+* S) (hi : Function.Injective ι)
    (σ : T →+* A) (href : ∀ x, IsUnit (σ x) → IsUnit x)
    (π : G →* (M S)ˣ) (π₀ : G →* (M A)ˣ) (t : G → T)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, σ (t g) = (π₀ g).val.trace)
    (h s : G) (α β : T) (u : Aˣ)
    (he : t h = α+β) (hd : ι (α*β) = (π h).val.det)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (ha : σ α = u.val) (hb : σ β = (u⁻¹).val)
    (hu : IsUnit (u.val - (u⁻¹).val)) :
    ∃ ρ : G →* (M T)ˣ, (∀ g, (ρ g).val.trace = t g) ∧
      (∀ g, ι (ρ g).val.det = (π g).val.det) ∧
      (∀ g, (ρ g).val.map σ = (π₀ g).val) := by
  have hu' := href (α-β) (by rw [map_sub,ha,hb]; exact hu)
  obtain ⟨z,hz⟩ := hu'.exists_right_inv
  let d : Data G T := ⟨t,h,s,α,β,z,0⟩
  have hm := Data.mixed_special (d := d) σ π₀ ht₀ hz hh ha hb s s
  rw [hs] at hm
  have hsm : σ (d.mixed s s) = 1 := by simpa [swap] using hm
  obtain ⟨r,hr⟩ := (href _ (hsm.symm ▸ isUnit_one)).exists_right_inv
  let D : Data G T := ⟨t,h,s,α,β,z,r⟩
  have hv : D.Valid := ⟨he,hz,hr⟩
  obtain ⟨ρ,hρ,htr,hdet⟩ := hv.realize ι hi π ht hd
  exact ⟨ρ,htr,hdet,fun g => by rw [hρ]; exact hv.special σ π₀ ht₀ hh hs ha hb g⟩

end Descent
end BinaryHecke.TraceLift
