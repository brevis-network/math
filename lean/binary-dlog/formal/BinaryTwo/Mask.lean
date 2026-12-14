import BinaryTwo.Isolation
import BinaryHermite.Mask

/-!
# The trace set for the two-polynomial system

The s-th power is an involution on the ambient base field. On the
trace sample sets it exchanges c with c^s. The elementary trace
polynomial bound supplies more than d*s sample points, including
when d equals two.
-/

namespace BinaryTwo.Mask

open Polynomial Finset BinaryHecke.Orbit
open BinaryHermite (UnitsAt U V)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] {d s : ℕ} {μ : Finset K} {z η c : K}

theorem q_power (p : Size d s) : s*s = 2^(s*s).log2 := by
  obtain ⟨a,ha⟩ := p.spow
  rw [ha,← pow_add,Nat.log2_two_pow]

theorem q_large (p : Size d s) : 4 ≤ s*s := by
  have := p.hd
  have := p.hs
  exact (show 2*2 ≤ s*s from Nat.mul_le_mul (by omega) (by omega))

theorem pow_fixed (M : UnitsAt (s*s) μ) (hz : z∈μ) : (z^s)^s=z := by
  rw [← pow_mul,M.fixed _ hz]

theorem base_mem (p : Size d s) (M : UnitsAt (s*s) μ) (hz : z∈μ) : z^s∈μ :=
  M.complete (by have := q_large p; omega) (pow_ne_zero _ (M.nz _ hz))
    (by rw [pow_right_comm,M.fixed _ hz])

variable [CharP K 2]

/-- The shifted mask evaluated at a base-field point. -/
theorem eval_sum (p : Size d s) (M : UnitsAt (s*s) μ) (hz : z∈μ) (η c : K) :
    (U s η c).eval z + z^s*(V s s c).eval z =
      z^s * (η + tr (s*s).log2 (z+c/z)) := by
  have hn := M.nz _ hz
  have hper := BinaryHermite.TraceCard.period (by have := q_large p; omega) hn (M.fixed _ hz)
  have hlog : (s*s).log2 = s.log2+s.log2 := by
    obtain ⟨a,ha⟩ := p.spow
    rw [ha,← pow_add,Nat.log2_two_pow,Nat.log2_two_pow]
  apply mul_right_cancel₀ hn
  rw [Isolation.trace_eval p.spow η c hn hper,hlog,tr,pow_succ]
  simp only [add_pow_char_pow]
  ring

variable [DecidableEq K]

theorem omega_card (p : Size d s) (M : UnitsAt (s*s) μ) (hη : η=0 ∨ η=1)
    (hc : c^(s*s)=c) : d*s < (omega (s*s) μ η c).card := by
  have hb := Nat.mul_le_mul_right s p.hs
  rw [Nat.mul_assoc] at hb
  have hd := p.hd
  have hs := p.hs
  have ht := Nat.mul_le_mul_right s hd
  apply lt_of_lt_of_le _ (BinaryHermite.TraceCard.lower_bound μ (q_power p) (q_large p)
    M.card (fun z hz => ⟨M.nz _ hz,M.fixed _ hz⟩) hη hc)
  omega

omit [CharP K 2] in
theorem mem_base (hz : z∈omega (s*s) μ η c) : z∈μ := (mem_filter.mp hz).1

theorem pow_mem (p : Size d s) (M : UnitsAt (s*s) μ) (hη : η=0 ∨ η=1)
    (hz : z∈omega (s*s) μ η c) : z^s∈omega (s*s) μ η (c^s) := by
  obtain ⟨hm,ht⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨base_mem p M hm,?_⟩
  obtain ⟨k,hk⟩ := p.spow
  have he : η^(2^k) = η := by
    rcases hη with hη|hη <;> simp [hη,zero_pow (show (2:ℕ)^k ≠ 0 by positivity)]
  have hv := congrArg (fun t : K => t^(2^k)) ht
  change (η + tr (s*s).log2 (z+c/z))^(2^k) = _ at hv
  rwa [add_pow_char_pow,he,← BinaryHermite.Mask.tr_power,add_pow_char_pow,div_pow,
    ← hk,one_pow] at hv

theorem pow_mem_iff (p : Size d s) (M : UnitsAt (s*s) μ) (hη : η=0 ∨ η=1)
    (hc : c^(s*s)=c) (hz : z∈μ) :
    z^s∈omega (s*s) μ η (c^s) ↔ z∈omega (s*s) μ η c := by
  refine ⟨fun he => ?_,pow_mem p M hη⟩
  have hh := pow_mem p M hη he
  rwa [pow_fixed M hz,← pow_mul,hc] at hh

/-- Bijection between the two trace sets. -/
theorem frobenius_bijOn (p : Size d s) (M : UnitsAt (s*s) μ) (hη : η=0 ∨ η=1)
    (hc : c^(s*s)=c) :
    Set.BijOn (fun z : K => z^s) (omega (s*s) μ η c) (omega (s*s) μ η (c^s)) := by
  refine ⟨fun _ hz => pow_mem p M hη hz,?_,?_⟩
  · intro x hx y hy he
    exact (pow_fixed M (mem_base hx)).symm.trans
      ((congrArg (fun z : K => z^s) he).trans (pow_fixed M (mem_base hy)))
  · intro y hy
    have hh := pow_mem p M hη hy
    rw [← pow_mul c,hc] at hh
    exact ⟨y^s,hh,pow_fixed M (mem_base hy)⟩

/-- Move the polynomial identity to the trace set with the other
coefficient. Both directions use the same s-th power map. -/
theorem swap_values (p : Size d s) (M : UnitsAt (s*s) μ) (hη : η=0 ∨ η=1)
    (hc : c^(s*s)=c) (W G : K[X]) :
    (∀ z∈omega (s*s) μ η c, W.eval (z^s) = G.eval z) ↔
    (∀ t∈omega (s*s) μ η (c^s), W.eval t = G.eval (t^s)) := by
  constructor
  · intro h t ht
    have hz := pow_mem p M hη ht
    rw [← pow_mul c,hc] at hz
    simpa only [pow_fixed M (mem_base ht)] using h _ hz
  · intro h z hz
    simpa only [pow_fixed M (mem_base hz)] using h _ (pow_mem p M hη hz)

theorem eval_indicator (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η=0 ∨ η=1) (hc : c^(s*s)=c) (hz : z∈μ) :
    (U s η c).eval z + z^s*(V s s c).eval z =
      if z∈omega (s*s) μ η c then z^s else 0 := by
  have hb := BinaryHermite.TraceCard.bit (m:=(s*s).log2) (z:=z) (c:=c) hη
    (by rwa [← q_power p]) (by rw [← q_power p,M.fixed _ hz])
  rw [eval_sum p M hz,omega]
  rcases hb with hb|hb <;> simp [hz,hb]

theorem eval_indicator_power (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η=0 ∨ η=1) (hc : c^(s*s)=c) (hz : z∈μ) :
    (U s η (c^s)).eval z + z^s*(V s s (c^s)).eval z =
      if z^s∈omega (s*s) μ η c then z^s else 0 := by
  have hc' : (c^s)^(s*s) = c^s := by rw [pow_right_comm,hc]
  have he := pow_mem_iff p M hη hc' hz
  rw [← pow_mul c,hc] at he
  simp only [eval_indicator p M hη hc' hz,he]

end BinaryTwo.Mask
