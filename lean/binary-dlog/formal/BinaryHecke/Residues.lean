import BinaryHecke.CRTBasic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

/-!
# Ray residues on the two Frobenius orbits of each sign

Use the representatives P, P+Q, -P, -P+Q, in that order. The input
from reciprocity is only that the character on principal divisors factors
through the four nonzero residues. Surjectivity of the four evaluations is
the weak approximation input. Both conditions are explicit below.

The remaining steps use cyclicity, the translation action, and a
nontriviality test in the residue field of the coefficient ring.
-/

namespace BinaryHecke.Residues

/-- A tuple at P, P+Q, -P, -P+Q. -/
abbrev Four (A : Type*) := A × A × A × A

variable {R : Type*} [CommRing R]

/-- Evaluation of a linear form in the four residue logarithms. -/
def dot (c v : Four R) : R :=
  c.1*v.1 + c.2.1*v.2.1 + c.2.2.1*v.2.2.1 + c.2.2.2*v.2.2.2

/-- Pullback by translation by -Q on functions. On the positive orbit
the wrapped residue undergoes inverse Frobenius over the quadratic
constants. On the negative orbit it undergoes forward Frobenius. -/
def shift (q : Rˣ) (v : Four R) : Four R :=
  ((q⁻¹).val^2*v.2.1, v.1, q.val^2*v.2.2.2, v.2.2.1)

/-- Equivariance of the residual functional under a single translation. -/
def Equivariant (q : Rˣ) (c : Four R) : Prop :=
  ∀ v, dot c (shift q v) = (q⁻¹).val * dot c v

/-- All four coefficients can be compared by testing four coordinates. -/
theorem shape {q : Rˣ} {c : Four R} (h : Equivariant q c)
    (hq : IsUnit (q.val^4-1)) :
    c = (c.1, (q⁻¹).val*c.1, 0, 0) := by
  obtain ⟨a,b,d,e⟩ := c
  have hb := h (1,0,0,0)
  have he := h (0,0,1,0)
  have hd := h (0,0,0,1)
  simp only [dot,shift,mul_zero,mul_one,add_zero,zero_add] at hb he hd
  have heq : d = 0 := by
    rw [he] at hd
    apply hq.mul_left_cancel
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero]
    calc
      _ = q.val ^ 2 * (d * q.val^2) := by ring
      _ = (q.val * (q⁻¹).val)^2 * d := by rw [hd]; ring
      _ = d := by simp
  simp [hb,he,heq]

theorem equivariant_iff {q : Rˣ} (hq : IsUnit (q.val^4-1)) (c : Four R) :
    Equivariant q c ↔ ∃ a : R, c = (a,(q⁻¹).val*a,0,0) := by
  constructor
  · intro h
    exact ⟨_, shape h hq⟩
  · rintro ⟨a,rfl⟩ v
    simp only [dot,shift,zero_mul,add_zero]
    ring

theorem value {q : Rˣ} {c : Four R} (h : Equivariant q c)
    (hq : IsUnit (q.val^4-1)) (v : Four R) :
    dot c v = c.1 * (v.1 + (q⁻¹).val*v.2.1) := by
  conv_lhs => rw [shape h hq]
  simp only [dot,zero_mul,add_zero]
  ring

/-- The factor 2 is essential even though the curve has characteristic 2.
The logarithm takes values in a different ring. -/
theorem rational_value {q : Rˣ} {c v : Four R} (h : Equivariant q c)
    (hq : IsUnit (q.val^4-1)) (hv : v.2.1=q.val*v.1) :
    dot c v = 2*c.1*v.1 := by
  rw [value h hq, hv, ← mul_assoc (q⁻¹).val, Units.inv_mul,one_mul]
  ring

/-- A nonzero reduced inertia character forces the positive coefficient
to be a unit, even for a nonreduced coefficient ring. -/
theorem unit_of_inertia {q : Rˣ} {c : Four R} (h : Equivariant q c)
    (hq : IsUnit (q.val^4-1)) {k : Type*} [Field k]
    (red : R →+* k) [IsLocalHom red]
    (hn : ∃ v : Four R, red (dot c v) ≠ 0) : IsUnit c.1 := by
  obtain ⟨v,hv⟩ := hn
  rw [value h hq, map_mul] at hv
  exact isUnit_of_map_unit red _ (left_ne_zero_of_mul hv).isUnit

/-- Local test for the nonresonance above. -/
theorem nonresonance {k : Type*} [Field k] (red : R →+* k) [IsLocalHom red]
    (q : Rˣ) (ho : 4 < orderOf (red q.val)) : IsUnit (q.val^4-1) := by
  apply isUnit_of_map_unit red
  rw [map_sub,map_pow,map_one]
  exact (sub_ne_zero.mpr fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h))) ho).isUnit

section Character

variable {A K : Type*} [CommGroup A] [CommGroup K]

/-- Four evaluation maps combined into a multiplicative map. The
residue group K in the application is the multiplicative group of the
large finite field. -/
def logs (L : K → R) (x : Four K) : Four R :=
  (L x.1,L x.2.1,L x.2.2.1,L x.2.2.2)

theorem log_pow {L : K → R} (hL : ∀ x y, L (x*y)=L x + L y) (x : K) (n : ℕ) :
    L (x^n) = (n:R) * L x := by
  induction n with
  | zero =>
    have h := hL 1 1
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact add_left_cancel (h.symm.trans (add_zero (L 1)).symm)
  | succ n ih => rw [pow_succ,hL,ih,Nat.cast_succ,add_mul,one_mul]

/-- The homomorphism on principal divisors is linear in the four
residue logs. This follows from weak approximation and the ray property,
without assuming the coefficients as additional data. -/
theorem linear_in_logs [Finite K] [IsCyclic K]
    (r : A →* Four K) (weak : Function.Surjective r)
    (L : K → R) (hL : ∀ x y, L (x*y)=L x+L y) (onto : Function.Surjective L)
    (B : A → R) (add : ∀ x y, B (x*y)=B x+B y)
    (ray : ∀ f g, r f=r g → B f=B g) :
    ∃ c : Four R, ∀ f, B f = dot c (logs L (r f)) := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := K)
  obtain ⟨u,hu⟩ := onto 1
  obtain ⟨a,ha⟩ := (hz u)
  rw [← ha,log_pow hL] at hu
  obtain ⟨x₀,h₀⟩ := weak (z,1,1,1)
  obtain ⟨x₁,h₁⟩ := weak (1,z,1,1)
  obtain ⟨y₀,k₀⟩ := weak (1,1,z,1)
  obtain ⟨y₁,k₁⟩ := weak (1,1,1,z)
  refine ⟨((a:R)*B x₀,(a:R)*B x₁,(a:R)*B y₀,(a:R)*B y₁),?_⟩
  intro f
  obtain ⟨m,hm⟩ := (hz (r f).1)
  obtain ⟨n,hn⟩ := (hz (r f).2.1)
  obtain ⟨i,hi⟩ := (hz (r f).2.2.1)
  obtain ⟨j,hj⟩ := (hz (r f).2.2.2)
  have hres : r f = r (x₀^m*x₁^n*y₀^i*y₁^j) := by
    simp [map_pow, h₀,h₁,k₀,k₁,hm,hn,hi,hj]
  rw [ray _ _ hres, add, add, add, log_pow add, log_pow add, log_pow add, log_pow add]
  simp only [dot,logs,← hm,← hn,← hi,← hj, log_pow hL]
  calc
    _ = ((m:R)*B x₀+n*B x₁+i*B y₀+j*B y₁) * ((a:R)*L z) := by rw [hu,mul_one]
    _ = _ := by ring

/-- These data isolate the reciprocity and geometric inputs. Here A is the
group of rational functions regular and nonvanishing at all four places,
B is the character on their principal divisors, and pull is the action
of translation on functions. -/
structure Ray (r : A →* Four K) (pull : A → A) (q : ℕ) (u : Rˣ)
    (L : K → R) (B : A → R) : Prop where
  weak : Function.Surjective r
  log_mul : ∀ x y, L (x*y)=L x+L y
  log_onto : Function.Surjective L
  add : ∀ x y, B (x*y)=B x+B y
  ray : ∀ f g, r f=r g → B f=B g
  cast : (q:R) = u.val
  deck : ∀ f, B (pull f) = (u⁻¹).val * B f
  pos0 : ∀ f, (r (pull f)).1 ^ (q^2) = (r f).2.1
  pos1 : ∀ f, (r (pull f)).2.1 = (r f).1
  neg0 : ∀ f, (r (pull f)).2.2.1 = (r f).2.2.2 ^ (q^2)
  neg1 : ∀ f, (r (pull f)).2.2.2 = (r f).2.2.1

namespace Ray

variable {r : A →* Four K} {pull : A → A} {q : ℕ} {u : Rˣ} {L : K → R} {B : A → R}

theorem shift_logs (D : Ray r pull q u L B) (f : A) :
    logs L (r (pull f)) = shift u (logs L (r f)) := by
  have h := congrArg L (D.pos0 f)
  rw [log_pow D.log_mul, Nat.cast_pow,D.cast] at h
  simp only [logs,shift,D.pos1 f,D.neg0 f,D.neg1 f, log_pow D.log_mul, Nat.cast_pow,D.cast]
  rw [← h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]

theorem onto_logs (D : Ray r pull q u L B) (v : Four R) :
    ∃ f : A, logs L (r f) = v := by
  rcases v with ⟨v₀,v₁,w₀,w₁⟩
  obtain ⟨a,rfl⟩ := D.log_onto v₀
  obtain ⟨b,rfl⟩ := D.log_onto v₁
  obtain ⟨c,rfl⟩ := D.log_onto w₀
  obtain ⟨d,rfl⟩ := D.log_onto w₁
  obtain ⟨f,hf⟩ := D.weak (a,b,c,d)
  exact ⟨f,by rw [hf]; rfl⟩

/-- Weak approximation allows the translated character to be tested on
arbitrary residue tuples. -/
theorem equivariant (D : Ray r pull q u L B) {c : Four R}
    (form : ∀ f, B f = dot c (logs L (r f))) : Equivariant u c := by
  intro v
  obtain ⟨f,rfl⟩ := D.onto_logs v
  rw [← D.shift_logs, ← form, ← form, D.deck]

variable [Finite K] [IsCyclic K]

/-- The negative residues vanish. The positive ones are related by q⁻¹.
This conclusion holds before any restriction to base-rational functions. -/
theorem ray_formula (D : Ray r pull q u L B) (hu : IsUnit (u.val^4 - 1)) :
    ∃ c : R, ∀ f, B f = c * (L (r f).1 + (u⁻¹).val * L (r f).2.1) := by
  obtain ⟨c, hc⟩ := linear_in_logs r D.weak L D.log_mul D.log_onto B D.add D.ray
  exact ⟨c.1, fun f => (hc f).trans (value (D.equivariant hc) hu _)⟩

/-- The same unit works for every regular function defined over the
original base. Nonvanishing of inertia is expressed by nonvanishing of
the reduced principal-divisor character on at least one test function. -/
theorem rational_logs (D : Ray r pull q u L B) {k : Type*} [Field k]
    (red : R →+* k) [IsLocalHom red] (ho : 4 < orderOf (red u.val))
    (hn : ∃ f : A, red (B f) ≠ 0) :
    ∃ c : R, IsUnit c ∧ ∀ f, (r f).2.1 = (r f).1^q → B f = 2*c*L (r f).1 := by
  obtain ⟨c,hc⟩ := linear_in_logs r D.weak L D.log_mul D.log_onto B D.add D.ray
  have h := D.equivariant hc
  have hq := nonresonance red u ho
  refine ⟨c.1, unit_of_inertia h hq red ?_, ?_⟩
  · obtain ⟨f,hf⟩ := hn
    exact ⟨logs L (r f),by rw [← hc f]; exact hf⟩
  · intro f hf
    rw [hc, rational_value h hq (by simp only [logs,hf,log_pow D.log_mul,D.cast])]
    rfl

end Ray
end Character

section Points

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D]

/-- The derivative evaluated on a pair of opposite points and the
double pole at the origin. This expression also counts a double zero
when the point has order two. -/
def pairValue (δ : E → R) (U : E) : R := δ U + δ (-U) - 2*δ 0

theorem pair_value (b : D →+ R) (pt : E → D) (δ : E → R)
    (he : ∀ U, b (pt U) = δ U) (U : E) :
    b (pt U + pt (-U) - 2 • pt 0) = pairValue δ U := by
  simp [pairValue,he,two_nsmul,two_mul]

variable {A K : Type*} [CommGroup A] [CommGroup K] [Finite K] [IsCyclic K]

/-- Principal divisors with a pair of opposite zeros. For the
application, use E = ker(π+1), take f = x + x(U) for nonzero U,
give δ = δ₁ ∘ φ for the chosen isogeny φ, and take r at the four
places above the marked degree-two point. -/
theorem point_table {r : A →* Four K} {pull : A → A} {q : ℕ} {u : Rˣ} {L : K → R}
    (div : A → D) (b : D →+ R) (pt : E → D) (δ : E → R)
    (he : ∀ U, b (pt U) = δ U) (H : Ray r pull q u L (b ∘ div))
    {k : Type*} [Field k] (red : R →+* k) [IsLocalHom red]
    (ho : 4 < orderOf (red u.val))
    (hn : ∃ f : A, red (b (div f)) ≠ 0) :
    ∃ c : R, IsUnit c ∧ ∀ (U : E) (f : A),
      div f = pt U + pt (-U) - 2 • pt 0 →
      (r f).2.1 = (r f).1 ^ q →
      pairValue δ U = 2*c*L (r f).1 := by
  obtain ⟨c,hc,hf⟩ := H.rational_logs red ho hn
  refine ⟨c,hc,?_⟩
  intro U f hdiv hrat
  rw [← pair_value b pt δ he, ← hdiv]
  exact hf f hrat

def difference (δ : E → R) (U : E) : R := δ (-(2 • U)) + δ (2 • U) - 2*δ 0

/-- Specialization to the Lang map π−1 restricted to ker(π+1). -/
theorem anti_table {r : A →* Four K} {pull : A → A} {q : ℕ} {u : Rˣ} {L : K → R}
    (div : A → D) (b : D →+ R) (pt : E → D) (δ : E → R)
    (he : ∀ U, b (pt U) = δ (-(2 • U))) (H : Ray r pull q u L (b ∘ div))
    {k : Type*} [Field k] (red : R →+* k) [IsLocalHom red]
    (ho : 4 < orderOf (red u.val))
    (hn : ∃ f : A, red (b (div f)) ≠ 0) :
    ∃ c : R, IsUnit c ∧ ∀ (U : E) (f : A),
      div f = pt U + pt (-U) - 2 • pt 0 →
      (r f).2.1 = (r f).1 ^ q →
      difference δ U = 2*c*L (r f).1 := by
  simpa only [pairValue, difference, smul_neg, neg_neg, smul_zero, neg_zero] using
    point_table div b pt (fun U => δ (-(2 • U))) he H red ho hn

end Points

section Composite

open BinaryHecke.CRT

/-- A large surviving prime gives the required eigenvalue separation.
This proof only needs a fourth-power cutoff. -/
theorem large_order {p q : ℕ} [NeZero p] (hq : 1 < q) (hp : q^4 < p)
    (hu : IsUnit (q : ZMod p)) : 4 < orderOf (q : ZMod p) := by
  by_contra! h
  have ho := orderOf_pos_iff.mpr hu.isOfFinOrder
  have hlt := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < q) h) hp
  have hp1 := Nat.one_lt_pow ho.ne' hq
  have he := ZMod.val_natCast_of_lt hlt
  rw [Nat.cast_pow,pow_orderOf_eq_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt
    (lt_trans hp1 hlt)] at he
  exact hp1.ne he

variable {N : ℕ} [NeZero N] {I E D : Type*} [AddCommGroup E] [AddCommGroup D]
  {A K : Type*} [CommGroup A] [CommGroup K] [Finite K] [IsCyclic K]

/-- An actual derivative vector over the composite modulus. Each local
coefficient is a unit, hence a single unit over the un-factored ring works
at all points simultaneously. All local character and reciprocity data
appear only in the hypotheses, not in the evaluated pairValues. -/
theorem composite_point_table
    {q : ℕ} (hq : 1 < q) (large : ∀ p : N.primeFactors, q^4 < (p:ℕ))
    (r : A →* Four K) (pull : A → A) (div : A → D)
    (pt : E → D) (δ : E → ZMod N) (L : K → ZMod N)
    (u : ∀ p : N.primeFactors, (ZMod (modN p))ˣ)
    (b : ∀ p : N.primeFactors, D →+ ZMod (modN p))
    (he : ∀ p U, b p (pt U) = red p (δ U))
    (ray : ∀ p, Ray r pull q (u p) ((red p) ∘ L) ((b p) ∘ div))
    (hn : ∀ p, ∃ f : A, residue p (b p (div f)) ≠ 0)
    (U : I → E) (f : I → A)
    (hdiv : ∀ i, div (f i) = pt (U i) + pt (-(U i)) - 2 • pt 0)
    (hrat : ∀ i, (r (f i)).2.1 = (r (f i)).1 ^ q) :
    ∃ v : ZMod N, IsUnit v ∧ ∀ i, pairValue δ (U i) = v * L (r (f i)).1 := by
  apply glue_proportional (fun i => pairValue δ (U i)) (fun i => L (r (f i)).1)
  intro p
  let _ : Fact (p:ℕ).Prime := ⟨prime p⟩
  let _ : IsLocalHom (residue p) :=
    ⟨fun x hx => (unit_iff p x).mpr hx.ne_zero⟩
  have hu : residue p (u p).val = (q : ZMod (p:ℕ)) := by
    rw [← (ray p).cast, map_natCast]
  have ho : 4 < orderOf (residue p (u p).val) := by
    rw [hu]
    apply large_order hq (large p)
    rw [← hu]
    exact (u p).isUnit.map _
  obtain ⟨c,hc,hf⟩ := point_table div (b p) pt ((red p) ∘ δ) (he p)
    (ray p) (residue p) ho (hn p)
  have hq4 : 2 < q^4 := by
    have hh : 2^4 ≤ q^4 := Nat.pow_le_pow_left hq 4
    omega
  have h2 : (2 : ZMod (p:ℕ)) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2), ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_trans hq4 (large p))
  refine ⟨2*c, ?_, ?_⟩
  · rw [map_mul,map_ofNat]
    exact mul_ne_zero h2 ((unit_iff p c).mp hc)
  · intro i
    simpa only [pairValue,map_sub,map_add,map_mul,map_ofNat,Function.comp_apply] using
      hf (U i) (f i) (hdiv i) (hrat i)

/-- The same conclusion for the special Lang map. -/
theorem composite_anti_table
    {q : ℕ} (hq : 1 < q) (large : ∀ p : N.primeFactors, q^4 < (p:ℕ))
    (r : A →* Four K) (pull : A → A) (div : A → D)
    (pt : E → D) (δ : E → ZMod N) (L : K → ZMod N)
    (u : ∀ p : N.primeFactors, (ZMod (modN p))ˣ)
    (b : ∀ p : N.primeFactors, D →+ ZMod (modN p))
    (he : ∀ p U, b p (pt U) = red p (δ (-(2 • U))))
    (ray : ∀ p, Ray r pull q (u p) ((red p) ∘ L) ((b p) ∘ div))
    (hn : ∀ p, ∃ f : A, residue p (b p (div f)) ≠ 0)
    (U : I → E) (f : I → A)
    (hdiv : ∀ i, div (f i) = pt (U i) + pt (-(U i)) - 2 • pt 0)
    (hrat : ∀ i, (r (f i)).2.1 = (r (f i)).1 ^ q) :
    ∃ v : ZMod N, IsUnit v ∧ ∀ i, difference δ (U i) = v * L (r (f i)).1 := by
  simpa only [pairValue,difference,smul_neg,neg_neg,smul_zero,neg_zero] using
    composite_point_table hq large r pull div pt (fun V => δ (-(2 • V))) L u b he ray hn U f hdiv hrat

end Composite

end BinaryHecke.Residues
