import BinaryHermite.Mask
import BinaryHecke.PlanSearch

/-!
# Anti-rational points at the Hermite sample positions

For each trace-one position one may take the first affine ordinate in
the labelled quadratic extension. Both choices yield the same abscissa.
The inverse Lang abscissa has full orbit and its conjugate linear factors
have no base-field root.
-/

namespace BinaryHermite.Samples

open BinaryHecke BinaryHecke.Orbit BinaryHecke.Finish

variable {q d r Q h : ℕ} {K E J : Type*} [Field K] [AddCommGroup E] [Field J]
  {A c : K} {μ : Finset K} {D : Elliptic.Data q d E K}

theorem alpha_ne (D : Elliptic.Data q d E K) (hq : 0 < q) : D.alpha ≠ 0 := by
  intro he
  exact D.alpha_moves (by rw [he,zero_pow hq.ne'])

theorem beta_period (D : Elliptic.Data q d E K) : D.alpha⁻¹^(q^d) = D.alpha⁻¹ := by
  rw [inv_pow,D.period]

theorem beta_full (D : Elliptic.Data q d E K) :
    Function.Injective (fun i : Fin d => D.alpha⁻¹^(q^i.val)) := by
  intro i j he
  dsimp only at he
  rw [inv_pow,inv_pow] at he
  exact D.full (inv_injective he)

theorem beta_nonzero (D : Elliptic.Data q d E K) (hq : 0 < q) (i : Fin d) :
    D.alpha⁻¹^(q^i.val) ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (alpha_ne D hq))

variable [CharP K 2]

theorem beta_no_root (D : Elliptic.Data q d E K) (hq : q=2^q.log2) {z : K} (hz : z^q=z)
    (i : Fin d) : (factor (D.alpha⁻¹^(q^i.val))).eval z ≠ 0 := by
  have ha := alpha_ne D (hq.symm ▸ Nat.pow_pos (by decide))
  have hn : D.alpha^(q^i.val) ≠ 0 := pow_ne_zero _ ha
  have hne : D.alpha^(q^i.val)+z ≠ 0 := by
    intro he
    have he' : (D.alpha+z)^(q^i.val) = 0 := by
      have hpow : q^i.val = 2^(q.log2*i.val) := by rw [pow_mul,← hq]
      rw [hpow,add_pow_char_pow,← hpow,fixed_iter hz]
      exact he
    exact pow_ne_zero _ (D.alpha_shift_ne hz) he'
  rw [factor,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,inv_pow]
  refine fun he => hne ?_
  have ht := congrArg (fun x => D.alpha^(q^i.val)*x) he
  simpa only [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hn,one_mul,mul_zero] using ht

theorem eta_bit (hq : q=2^q.log2) (hA : A^q=A) :
    tr q.log2 A = 0 ∨ tr q.log2 A = 1 :=
  tr_bit (by rwa [← hq])

variable [DecidableEq K]

/-- An explicit lift for each sample. The only ordinate search is in
the quadratic extension of the base field. -/
def sample (A c : K) (mk : K → K → E) (ι : J →+* K) (labels : J ≃ Fin (q^2)) (z : K) : E :=
  mk z (PlanSearch.ordinate A c z ι labels)

omit [DecidableEq K] in
theorem lift (D : Elliptic.Data q d E K) (hcurve : Anti.Curve D A c)
    (hq : q=2^q.log2) (hc : c^q=c)
    {z : K} (hn : z ≠ 0) (hz : z^q=z)
    (ht : tr q.log2 A + tr q.log2 (z+c/z) = 1) :
    ∃ V : E, V ≠ 0 ∧ D.π V = -V ∧ D.x V = z := by
  apply Anti.lift_of_trace D hcurve hq hc hn hz
  rw [← tr_add] at ht
  rw [show z + A + c/z = A+(z+c/z) by ring]
  exact ht

variable [Fintype K]

/-- For z nonzero, the trace criterion is equivalent to anti-rationality
of any point lying over z. -/
theorem mem_iff (D : Elliptic.Data q d E K) (model : Anti.Ordinary D A c)
    (hq : q=2^q.log2) (hq' : 1 < q) (hd : Even d) (hμ : UnitsAt q μ)
    (hK : Fintype.card K=q^d) (hA : A^q=A) (hc : c^q=c) {z : K} (hn : z ≠ 0) :
    z ∈ Mask.omega q μ (tr q.log2 A) c ↔
      ∃ V : E, V ≠ 0 ∧ D.π V = -V ∧ D.x V = z := by
  rw [Mask.omega,Finset.mem_filter]
  refine ⟨fun h => lift D (model.curve hK hq hd hA hc) hq hc hn (hμ.fixed _ h.1) h.2,?_⟩
  rintro ⟨V,hv,hπ,rfl⟩
  have hz := D.fixed_anti hv hπ
  refine ⟨hμ.complete hq' hn hz,?_⟩
  let w := (model.y V + c)/D.x V
  have hw : w^2+w = A+(D.x V + c / D.x V) := by
    unfold w
    rw [div_pow,CharTwo.add_sq]
    have he := model.affine V hv
    field_simp
    grind
  have hwq : w^(2^q.log2) = w+1 := by
    unfold w
    rw [div_pow,add_pow_char_pow,← hq,← model.coord V hv,hπ,model.neg _ hv,hc,hz]
    field_simp
    ring
  rw [← tr_add,← hw,tr_sq_add,hwq]
  grind

variable [Fintype J]

theorem sample_spec (D : Elliptic.Data q d E K) (model : Anti.Ordinary D A c)
    (hq : q=2^q.log2) (hd : Even d) (hμ : UnitsAt q μ) (hK : Fintype.card K=q^d)
    (hA : A^q=A) (hc : c^q=c) {mk : K → K → E} (hmk : Represents D A c mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2)) :
    ∀ z ∈ Mask.omega q μ (tr q.log2 A) c,
      let V := sample A c mk ι labels z
      V ≠ 0 ∧ D.π V = -V ∧ D.x V = z := by
  intro z hz
  obtain ⟨hzμ,ht⟩ := Finset.mem_filter.mp hz
  have hcurve := model.curve hK hq hd hA hc
  have hpoint := lift D hcurve hq hc (hμ.nz _ hzμ) (hμ.fixed _ hzμ) ht
  exact PlanSearch.lift_spec model hmk ι labels (hμ.nz _ hzμ) hpoint

end BinaryHermite.Samples
