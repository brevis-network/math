import BinaryHecke.CocycleBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Fixed-determinant deformations and trace-zero cocycles

All identities hold over an arbitrary commutative ring, including the
coefficient rings of positive prime-power characteristic. The input
representation and its first-order deformation are hypotheses.
-/

namespace BinaryHecke.Cocycle

variable {R G : Type*} [CommRing R] [Group G]

section Linear

variable (ρ : G →* (M R)ˣ) (D E : G → M R)

theorem coc_sub (g : G) : coc ρ (D-E) g = coc ρ D g - coc ρ E g := by
  rw [coc,Pi.sub_apply,sub_mul]; rfl

theorem coc_smul (r : R) (g : G) : coc ρ (r • D) g = r • coc ρ D g := by
  rw [coc,Pi.smul_apply,smul_mul_assoc]; rfl

omit [Group G] in
theorem dtrace_sub (g : G) : dtrace (D-E) g = dtrace D g - dtrace E g := by
  rw [dtrace,Pi.sub_apply,Matrix.trace_sub]; rfl

omit [Group G] in
theorem dtrace_smul (r : R) (g : G) : dtrace (r • D) g = r * dtrace D g := by
  rw [dtrace,Pi.smul_apply,Matrix.trace_smul]; rfl

theorem coc_times (g : G) : coc ρ D g * (ρ g).val = D g := by
  rw [coc,mul_assoc,Units.inv_mul,mul_one]

theorem act_times (g : G) (A : M R) : act ρ g A * (ρ g).val = (ρ g).val * A := by
  rw [act,mul_assoc,Units.inv_mul,mul_one]

theorem act_trivial {g : G} (hg : ρ g = 1) (A : M R) : act ρ g A = A := by
  simp [act,hg]

end Linear

theorem ddet_sub (A B C : M R) : ddet A (B-C) = ddet A B - ddet A C := by
  simp only [ddet, Matrix.sub_apply]
  ring

theorem ddet_smul (A B : M R) (r : R) : ddet A (r • B) = r * ddet A B := by
  simp only [ddet, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The determinant condition is precisely vanishing of the trace of
the logarithmic derivative, because the determinant is a unit. -/
theorem ddet_times (A B : M R) : ddet A (B*A) = B.trace * A.det := by
  simp only [ddet, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

theorem ddet_eq_iff (A : (M R)ˣ) (B : M R) :
    ddet A.val B = 0 ↔ (B*(A⁻¹).val).trace = 0 := by
  have hu : IsUnit A.val.det := A.isUnit.map (Matrix.detMonoidHom : M R →* R)
  have h := ddet_times A.val (B*(A⁻¹).val)
  rw [mul_assoc,Units.inv_mul,mul_one] at h
  rw [h]
  exact ⟨fun he => hu.mul_right_cancel (he.trans (zero_mul _).symm),fun he => by rw [he,zero_mul]⟩

namespace Deriv

variable {ρ : G →* (M R)ˣ} {D E : G → M R}

theorem sub (h : Deriv ρ D) (h' : Deriv ρ E) : Deriv ρ (D-E) := by
  constructor
  · intro g t
    simp only [Pi.sub_apply,h.leibniz,h'.leibniz,sub_mul,mul_sub]
    abel
  · intro g
    rw [Pi.sub_apply,ddet_sub,h.detzero,h'.detzero,sub_self]

theorem smul (h : Deriv ρ D) (r : R) : Deriv ρ (r • D) := by
  constructor
  · intro g t
    simp only [Pi.smul_apply,h.leibniz,smul_mul_assoc,mul_smul_comm,smul_add]
  · intro g
    rw [Pi.smul_apply,ddet_smul,h.detzero,mul_zero]

theorem coc_trace (h : Deriv ρ D) (g : G) : (coc ρ D g).trace = 0 :=
  (ddet_eq_iff _ _).mp (h.detzero g)

theorem coc_mul (h : Deriv ρ D) (g t : G) :
    coc ρ D (g*t) = coc ρ D g + act ρ g (coc ρ D t) := by
  apply (ρ (g*t)).isUnit.mul_right_cancel
  rw [coc_times, h.leibniz, map_mul, Units.val_mul, add_mul,
    ← mul_assoc, coc_times, ← mul_assoc (act ρ g _), act_times, mul_assoc (ρ g).val,
    coc_times]

theorem coc_conj (h : Deriv ρ D) (a g : G) (hg : ρ g=1) :
    coc ρ D (a*g*a⁻¹) = act ρ a (coc ρ D g) := by
  have ht : ρ (a*g*a⁻¹) = 1 := by rw [map_mul,map_mul,hg,mul_one,map_inv,mul_inv_cancel]
  have he := h.coc_mul (a*g*a⁻¹) a
  rw [mul_assoc,inv_mul_cancel,mul_one,act_trivial ρ ht,h.coc_mul,add_comm] at he
  exact (add_right_cancel he).symm

theorem coc_add (h : Deriv ρ D) (g t : G) (hg : ρ g=1) :
    coc ρ D (g*t) = coc ρ D g + coc ρ D t := by
  rw [h.coc_mul,act_trivial ρ hg]

/-- Inner first-order deformations have zero trace at every element. -/
theorem dtrace_zero (_h : Deriv ρ D) (A : M R)
    (hA : ∀ g, coc ρ D g = A - act ρ g A) (g : G) : dtrace D g = 0 := by
  rw [dtrace, ← coc_times ρ D g,hA,sub_mul,act_times,Matrix.trace_sub,
    Matrix.trace_mul_comm,sub_self]

end Deriv

theorem swap_sq (R : Type*) [CommRing R] : swap R * swap R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two]

theorem diag_inv (u : Rˣ) : diag u * diag u⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,Matrix.mul_apply,Fin.sum_univ_two]

theorem act_swap {ρ : G →* (M R)ˣ} {s : G} (hs : (ρ s).val = swap R) (A : M R) :
    act ρ s A = swap R * A * swap R := by
  have hi : ((ρ s)⁻¹).val = swap R := by
    apply (ρ s).isUnit.mul_left_cancel
    rw [Units.mul_inv,hs,swap_sq]
  rw [act,hi,hs]

theorem act_diag {ρ : G →* (M R)ˣ} {a : G} {u : Rˣ} (ha : (ρ a).val = diag u)
    (A : M R) : act ρ a A = diag u * A * diag u⁻¹ := by
  have hi : ((ρ a)⁻¹).val = diag u⁻¹ := by
    apply (ρ a).isUnit.mul_left_cancel
    rw [Units.mul_inv,ha,diag_inv]
  rw [act,hi,ha]

theorem act_diag_upper {ρ : G →* (M R)ˣ} {a : G} {u : Rˣ} (ha : (ρ a).val = diag u)
    (A : M R) : (act ρ a A) 0 1 = u.val^2 * A 0 1 := by
  rw [act_diag ha]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [diag]
  ring

namespace Deriv

variable {ρ : G →* (M R)ˣ} {D : G → M R}

/-- Squaring a Frobenius acting by the exchange matrix gives the
upper-right entry of the cocycle as exactly the trace derivative. -/
theorem upper_sq (h : Deriv ρ D) (s : G) (hs : (ρ s).val = swap R) :
    upper ρ D (s^2) = dtrace D s := by
  have he : ρ (s^2) = 1 := by
    apply Units.ext
    rw [sq,map_mul,Units.val_mul,hs,swap_sq,Units.val_one]
  rw [upper,coc,he,inv_one,Units.val_one,mul_one,sq,h.leibniz,hs]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply]
  simp [swap,dtrace,Matrix.trace_fin_two]

/-- Translation by a diagonal element multiplies the upper-right
entry by the square of its character. -/
theorem upper_conj (h : Deriv ρ D) (a g : G) {u : Rˣ} (ha : (ρ a).val = diag u)
    (hg : ρ g = 1) : upper ρ D (a*g*a⁻¹) = u.val^2 * upper ρ D g := by
  rw [upper,h.coc_conj a g hg,act_diag_upper ha,upper]

theorem upper_add (h : Deriv ρ D) (g t : G) (hg : ρ g=1) :
    upper ρ D (g*t) = upper ρ D g + upper ρ D t := by
  rw [upper,h.coc_add g t hg,Matrix.add_apply,upper,upper]

end Deriv

section Inner

/-- Infinitesimal conjugation by `1+t A` over the dual numbers. -/
def inner (ρ : G →* (M R)ˣ) (A : M R) (g : G) : M R :=
  A * (ρ g).val - (ρ g).val * A

theorem coc_inner (ρ : G →* (M R)ˣ) (A : M R) (g : G) :
    coc ρ (inner ρ A) g = A - act ρ g A := by
  apply (ρ g).isUnit.mul_right_cancel
  rw [coc_times,sub_mul,act_times,inner]

theorem inner_trace (ρ : G →* (M R)ˣ) (A : M R) (g : G) :
    dtrace (inner ρ A) g = 0 := by
  rw [dtrace,inner,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem inner_deriv (ρ : G →* (M R)ˣ) (A : M R) : Deriv ρ (inner ρ A) := by
  constructor
  · intro a b
    simp only [inner,map_mul,Units.val_mul,sub_mul,mul_sub,mul_assoc]
    abel
  · intro g
    rw [ddet_eq_iff]
    change (coc ρ (inner ρ A) g).trace = 0
    rw [coc_inner,Matrix.trace_sub,act,Matrix.trace_mul_comm,Units.inv_mul_cancel_left,sub_self]

/-- The images of `1,a,s,a*s` detect every matrix through trace
pairings whenever the two diagonal eigenvalues remain distinct. -/
theorem separate (u : Rˣ) (hu : IsUnit (u.val - (u⁻¹).val)) (A : M R)
    (h0 : A.trace = 0) (h1 : (A * diag u).trace = 0)
    (h2 : (A * swap R).trace = 0) (h3 : (A * (diag u * swap R)).trace = 0) :
    A = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 h2 h3
  simp [diag,swap] at h1 h2 h3
  have h00 : A 0 0 = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero]
    grind
  have h01 : A 0 1 = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero]
    grind
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- Explicit conjugation matrix matching derivatives at both
dihedral generators. The element `r` inverts the eigenvalue difference. -/
theorem matching (u : Rˣ) (r : R) (hr : (u.val - (u⁻¹).val)*r=1)
    (B C : M R) (hB : B.trace=0) (hC : C.trace=0)
    (dB : ddet (diag u) B=0) (dC : ddet (swap R) C=0)
    (ht : (B * swap R + diag u * C).trace=0) :
    ∃ A : M R, B = A * diag u - diag u * A ∧ C = A * swap R - swap R * A := by
  refine ⟨!![C 0 1, -B 0 1 * r; B 1 0 * r, 0], ?_⟩
  simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    ddet] at hB hC dB dC ht
  simp [diag,swap] at dB dC ht
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [diag, swap] <;> grind

end Inner

namespace Deriv

variable {ρ : G →* (M R)ˣ} {D : G → M R}

/-- Vanishing at the two test elements, together with trace vanishing,
forces the derivative itself to vanish identically. -/
theorem zero_of_tests (h : Deriv ρ D) (a s : G) {u : Rˣ}
    (ha : (ρ a).val = diag u) (hs : (ρ s).val = swap R)
    (hu : IsUnit (u.val - (u⁻¹).val)) (ht : ∀ g, dtrace D g = 0)
    (da : D a = 0) (ds : D s = 0) : D = 0 := by
  have das : D (a*s) = 0 := by rw [h.leibniz,da,ds,zero_mul,mul_zero,add_zero]
  funext g
  have hgt (b : G) (db : D b = 0) : (D g * (ρ b).val).trace=0 := by
    have hv := ht (g*b)
    rw [dtrace,h.leibniz,db,mul_zero,add_zero] at hv
    exact hv
  have h1 := hgt a da
  have h2 := hgt s ds
  have h3 := hgt (a*s) das
  rw [ha] at h1
  rw [hs] at h2
  rw [map_mul,Units.val_mul,ha,hs] at h3
  exact separate u hu (D g) (ht g) h1 h2 h3

/-- A trace-zero derivative is inner on the displayed absolutely
irreducible dihedral representation. This holds over any commutative
coefficient ring in which the eigenvalue difference is invertible. -/
theorem inner_of_dtrace_zero (h : Deriv ρ D) (a s : G) {u : Rˣ}
    (ha : (ρ a).val = diag u) (hs : (ρ s).val = swap R)
    (hu : IsUnit (u.val - (u⁻¹).val)) (ht : ∀ g, dtrace D g = 0) :
    ∃ A : M R, ∀ g, coc ρ D g = A - act ρ g A := by
  have hab := h.detzero a
  have hsb := h.detzero s
  have has := ht (a*s)
  rw [ha] at hab
  rw [hs] at hsb
  rw [dtrace,h.leibniz,ha,hs] at has
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  obtain ⟨A,hA,hS⟩ := matching u r hr (D a) (D s) (ht a) (ht s) hab hsb has
  have he := (h.sub (inner_deriv ρ A)).zero_of_tests a s ha hs hu
    (fun g => by rw [dtrace_sub,ht,inner_trace,sub_self])
    (by rw [Pi.sub_apply,inner,ha,hA,sub_self])
    (by rw [Pi.sub_apply,inner,hs,hS,sub_self])
  rw [sub_eq_zero.mp he]
  exact ⟨A,coc_inner ρ A⟩

end Deriv
end BinaryHecke.Cocycle
