import BinaryHermite.Period
import BinaryHermite.PointDecoder

/-!
# Two-point smooth calculation and a period certificate

The retained component needs only the common powers of the two input
elements raised to S. On the complementary component, digit searches
use the two inputs raised to L. Thus no small-prime table over all
sample positions is needed. Even on failure the reported period gives
a directly checkable proof of nonmembership.
-/

namespace BinaryHermite

open BinaryHecke BinaryLog BinaryKummer

variable {n a q d : ℕ} {K E I J G : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem Report.Valid.unique {x y : K} {r t : Report} (hr : Report.Valid x y r) (ht : Report.Valid x y t) : r = t := by
  obtain ⟨a,b⟩ := r
  obtain ⟨c,d⟩ := t
  exact congrArg₂ Report.mk (hr.order.trans ht.order.symm) (Correct.unique hr.correct ht.correct)

namespace Square

variable {Ω : Finset K} {α : K} {recover : (K → K) → ℕ}

/-- Evaluate the retained logarithm directly from the sample labels. -/
def retainedLog (_P : Square n a q d) (Ω : Finset K) (recover : (K → K) → ℕ)
    (t : Ω → ℕ) (x : K) : ℕ :=
  Normalize.relativeLog Ω recover ((q^d-1)/remaining n q) t (x^smooth n q)

/-- The small-prime routine here has precisely two field inputs. -/
def pairReport (P : Square n a q d) (Ω : Finset K) (recover : (K → K) → ℕ)
    (t : Ω → ℕ) (x y : K) : Report :=
  let L := remaining n q
  let small := Report.ph _ P.factors (x^L) (y^L)
  let big := Report.fromLogs L (P.retainedLog Ω recover t x) (P.retainedLog Ω recover t y)
  Report.merge small big

theorem pairReport_correct (P : Square n a q d)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (t : Ω → ℕ)
    (ht : ∃ γ : K, orderOf γ = remaining n q ∧
      ∀ i, γ ^ t i = Normalize.bases Ω α (norm n q d) i ^ smooth n q)
    (x y : K) (hx : x^(2^n-1)=1) (hy : y^(2^n-1)=1) :
    Report.Valid x y (P.pairReport Ω recover t x y) := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  have hm : 0 < smooth n q * remaining n q := by rw [P.smooth_mul]; exact P.M_pos
  rw [← P.smooth_mul] at hx hy
  obtain ⟨γ,hγ,he⟩ := ht
  have ha (i) : γ ^ t i = Normalize.bases Ω α ((q^d-1)/remaining n q) i := by
    rw [he,Normalize.bases,Normalize.bases,← pow_mul,P.projection_power]
  have hb := Nat.div_mul_cancel P.full_order_dvd
  have hp : 0 < (q^d-1)/remaining n q := Nat.pos_of_mul_pos_right
    (hb.symm ▸ P.full_order_pos)
  have hl (u : K) (hu : u^(smooth n q*remaining n q)=1) :
      γ ^ P.retainedLog Ω recover t u = u^smooth n q :=
    Normalize.relativeLog_pow hrec hα hp hb hγ ha (by rw [← pow_mul,hu])
  exact Report.merge_correct P.strip_disjoint hm hx hy
    (Report.ph_correct P.factors (by rw [← pow_mul,mul_comm,hx])
      (by rw [← pow_mul,mul_comm,hy]))
    (Report.fromLogs_correct P.remaining_pos hγ (hl x hx) (hl y hy))

theorem pairReport_verified [Fintype K] (P : Square n a q d)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K=q^d)
    (sample : K → E) (log : E → ZMod (remaining n q))
    (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs)
    (hv : P.verify Ω α sample log zs = true)
    (x y : K) (hx : x^(2^n-1)=1) (hy : y^(2^n-1)=1) :
    Report.Valid x y (P.pairReport Ω recover (Normalize.large Ω sample log) x y) := by
  have hm : 0 < smooth n q * remaining n q := by rw [P.smooth_mul]; exact P.M_pos
  have hb : norm n q d * (smooth n q * remaining n q) = q^d-1 := by
    rw [P.smooth_mul,P.norm_mul]
  have hpow := (Normalize.verify_iff hrec.separates hα (Normalize.periods hn (by rw [hK]))
    hm P.norm_pos hb _ _ (Scalars.indices_cover cover)).mp hv
  exact P.pairReport_correct hrec hα _ hpow x y hx hy

end Square

namespace PointDecoder

open Family (positions units units_spec points points_cover shift_ne)
open Square (remaining)

variable [AddCommGroup E] [Field I] [DecidableEq I] [Field J] {A c : K} {mk : K → K → E}
  (B : PointDecoder d q K) (P : Square n a q d) (D : Elliptic.Data q d E K)

/-- Rejection is the outer none. A successful computation reports the
order of the input base together with its least logarithm or a negative
answer. Both components are evaluated even on nonmembership. -/
def report (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (log : E → ZMod (remaining n q))
    (x y : K) : Option Report :=
  if accepts P D A c mk e ι idx labels log then
    let Ω := positions q (units e idx) A c
    let t := Normalize.large Ω (Samples.sample A c mk ι labels) log
    some (P.pairReport Ω (B.decode (points e idx A c) D.alpha⁻¹) t x y)
  else none

theorem report_none (A c : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2)) (log : E → ZMod (remaining n q))
    (x y : K) :
    B.report P D A c mk e ι idx labels log x y = none ↔
      accepts P D A c mk e ι idx labels log = false := by
  unfold report
  split <;> simp_all

variable [CharP K 2] [Fintype K] [Field G] [Fintype G]
  (hA : A^q=A) (hc : c^q=c) (e : I →+* K) (ι : J →+* K)
  (idx : I ≃ Fin q) (labels : J ≃ Fin (q^2))
  (log : E → ZMod (remaining n q)) (hK : Fintype.card K=q^d)
  (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hA hc hK hG hx hy

/-- Unconditional soundness for every accepted table. -/
theorem report_sound (r : Report)
    (ha : B.report P D A c mk e ι idx labels log (f x) (f y) = some r) :
    Report.Valid x y r := by
  have hpow (z : G) (hz : z ≠ 0) : f z ^ (2^n-1) = 1 := by
    rw [← hG,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hz,map_one]
  unfold report at ha
  split at ha
  next hv =>
    rw [← Option.some.inj ha]
    apply Report.Valid.of_map f
    exact P.pairReport_verified (B.spec P D hA hc e idx) (Samples.alpha_ne D P.q_pos)
      (shift_ne D (units_spec e idx) A c) hK (Samples.sample A c mk ι labels) log _
      (points_cover e idx A c) hv _ _ (hpow x hx) (hpow y hy)
  next => contradiction

/-- Characterization of the whole report, including the base order. -/
theorem report_iff (r : Report) :
    B.report P D A c mk e ι idx labels log (f x) (f y) = some r ↔
      accepts P D A c mk e ι idx labels log = true ∧ Report.Valid x y r := by
  constructor
  · intro hr
    refine ⟨?_,B.report_sound P D hA hc e ι idx labels log hK hG f x y hx hy r hr⟩
    by_contra! h
    have hn := (B.report_none P D A c mk e ι idx labels log (f x) (f y)).mpr (by simpa using h)
    rw [hr] at hn
    contradiction
  · rintro ⟨hv,hv'⟩
    have he : (B.report P D A c mk e ι idx labels log (f x) (f y)).isSome := by
      simp [report,hv]
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp he
    rw [ht,(B.report_sound P D hA hc e ι idx labels log hK hG f x y hx hy t ht).unique hv']

/-- Discarding the additional period gives the earlier checked solver
on every embedded input, regardless of table correctness. -/
theorem report_eq_run :
    (B.report P D A c mk e ι idx labels log (f x) (f y)).map Report.answer =
      B.run P D A c mk e ι idx labels log (f x) (f y) := by
  cases hr : B.report P D A c mk e ι idx labels log (f x) (f y) with
  | none =>
    have he := (B.report_none P D A c mk e ι idx labels log _ _).mp hr
    change none = _
    cases ha : B.run P D A c mk e ι idx labels log (f x) (f y) with
    | none => rfl
    | some answer =>
      have hv := ((B.result_iff P D hA hc e ι idx labels log hK hG f x y hx hy _).mp ha).1
      exact (Bool.false_ne_true (he.symm.trans hv)).elim
  | some r =>
    have hv := (B.report_iff P D hA hc e ι idx labels log hK hG f x y hx hy r).mp hr
    exact ((B.result_iff P D hA hc e ι idx labels log hK hG f x y hx hy _).mpr
      ⟨hv.1,hv.2.correct⟩).symm

variable [Fintype J] (model : Anti.Ordinary D A c) (hmk : Finish.Represents D A c mk)
  (W : Projection K (q^d-1) (remaining n q)) (ht : Finish.Relative D W log)

include model hmk ht in
theorem report_complete :
    ∃ r, B.report P D A c mk e ι idx labels log (f x) (f y) = some r ∧ Report.Valid x y r := by
  have hv := B.accepted P D hA hc e ι idx labels log hK model hmk W ht
  have he : (B.report P D A c mk e ι idx labels log (f x) (f y)).isSome := by
    simp [report,hv]
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp he
  exact ⟨r,hr,B.report_sound P D hA hc e ι idx labels log hK hG f x y hx hy r hr⟩

end PointDecoder
end BinaryHermite
