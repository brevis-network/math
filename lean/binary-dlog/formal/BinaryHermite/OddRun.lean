import BinaryHermite.OddCRT
import BinaryHermite.ScalarSolve

/-!
# From the odd equations to the relative logarithm samples

A geometric reference supplies one solution with the required relative
scalar entries. Its primitivity follows from the power decoder's
uniqueness property. The finite projected solver obtains a unit multiple
over the composite ring. Neither the reference solution nor a prime
factorization occurs in the computation.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke BinaryHecke.Parameters BinaryKummer BinaryLog

variable {E F I B K : Type*} [AddCommGroup B] [Field K]
  {n a q d C L : ℕ} {D : Elliptic.Data q d B K}
  {Ω : Finset K} {φ : D.twist → I}

/-- One chosen sample point above each required abscissa. -/
def Samples (D : Elliptic.Data q d B K) (Ω : Finset K) (sample : K → B) : Prop :=
  ∀ z ∈ Ω, sample z ≠ 0 ∧ D.π (sample z) = -sample z ∧ D.x (sample z) = z

/-- Use the common scalar in the two opposite entries and the entry
at the origin. -/
theorem Samples.relative [DecidableEq B] {sample : K → B} (hs : Samples D Ω sample)
    {v : I → ZMod L} {W : Projection K (q^d-1) L}
    (ht : Bridge.Relative φ v (Bridge.target D W)) :
    ∃ t : ZMod L, IsUnit t ∧
      ∀ z ∈ Ω, Bridge.extract D φ v (sample z) = t * W.log (D.alpha+z) := by
  obtain ⟨t,ht,he⟩ := ht
  refine ⟨t,ht,?_⟩
  intro z hz
  obtain ⟨hn,hπ,hx⟩ := hs z hz
  let b : D.twist := ⟨sample z,hπ⟩
  have hb : b ≠ 0 := fun h => hn (congrArg Subtype.val h)
  rw [Bridge.extract,dif_pos hπ]
  exact (he b hb).trans (by rw [Bridge.target,show D.x b.val = z from hx])

variable [Fintype F] [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I]
  [DecidableEq F] [DecidableEq B]

/-- The actual projected solve, followed by the three-entry extraction. -/
def logs (D : Elliptic.Data q d B K) (φ : D.twist → I)
    (M : I → Matrix E F (ZMod L)) (h : E → ZMod L)
    (es : List E) (fs : List F) (ops : List I) : B → ZMod L :=
  Bridge.extract D φ ((OddSolve.solve (equations M h) (ops.product es) fs ops).1 ∘ Sum.inr)

/-- The remaining geometric existence input is a mathematical
solution of the odd equations carrying the target relative values. -/
def Reference (M : I → Matrix E F (ZMod L)) (h : E → ZMod L)
    (φ : D.twist → I) (W : Projection K (q^d-1) L) : Prop :=
  ∃ (x : F → ZMod L) (v : I → ZMod L), (∀ i, M i *ᵥ x = v i • h) ∧
    Bridge.Relative φ v (Bridge.target D W)

variable [Fintype K] {s : Scalars n a q d C}
  {M : I → Matrix E F (ZMod (remaining n q C))} {h : E → ZMod (remaining n q C)}
  {sample : K → B} {recover : (K → K) → ℕ}
  {W : Projection K (q^d-1) (remaining n q C)}

omit [Fintype F] [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq F] in
/-- Primitivity is deduced from relative-power recovery, without
assuming that any specified single coordinate is a unit. -/
theorem reference_primitive (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω D.alpha⁻¹ (q^d-1) recover) (hα : D.alpha ≠ 0)
    (hn : ∀ z ∈ Ω, D.alpha+z ≠ 0) (hK : Fintype.card K = q^d)
    (hs : Samples D Ω sample)
    {v : I → ZMod (remaining n q C)} (ht : Bridge.Relative φ v (Bridge.target D W)) :
    Presentation.Primitive v := by
  have hp := s.primitive hrec hα hn hK W sample (Bridge.extract D φ v) (hs.relative ht)
  apply OddVerify.extract_primitive (D:=D) (φ:=φ)
  intro r hr
  exact hp r fun i => hr (sample i.val)

namespace HasLifts

variable (H : HasLifts s M h)
  (hrec : Normalize.RecoverSpec Ω D.alpha⁻¹ (q^d-1) recover) (hα : D.alpha ≠ 0)
  (hn : ∀ z ∈ Ω, D.alpha+z ≠ 0) (hK : Fintype.card K = q^d)
  (hs : Samples D Ω sample) (href : Reference M h φ W)
  (es : List E) (fs : List F) (ops : List I)
  (he : ∀ e, e ∈ es) (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops)

include H hrec hα hn hK hs href he hf hi

/-- The projected scalar block of the computed solution satisfies
the relative identity for all nonzero anti-rational points. -/
theorem scalar_relative :
    Bridge.Relative φ
      ((OddSolve.solve (equations M h) (ops.product es) fs ops).1 ∘ Sum.inr)
      (Bridge.target D W) := by
  let _ : NeZero (remaining n q C) := ⟨s.remaining_pos.ne'⟩
  obtain ⟨x,v,hx,ht⟩ := href
  have hp := reference_primitive s hrec hα hn hK hs ht
  let z := Sum.elim x v
  have hz : ∀ j, equations M h j ⬝ᵥ z = 0 := (equations_iff M h z).mpr hx
  have hr : ∀ j, j ∈ ops.product es := fun j => List.mem_product.mpr ⟨hi j.1,he j.2⟩
  exact OddCertified.solve_relative (equations M h) (ops.product es) fs ops
    hr hf hi z hz hp H.compatible ht

/-- Extract the entire relative point table. -/
theorem relative : Finish.Relative D W (logs D φ M h es fs ops) := by
  obtain ⟨v,hv,ht⟩ := H.scalar_relative hrec hα hn hK hs href es fs ops he hf hi
  refine ⟨v,hv,?_⟩
  intro z hz hπ
  rw [logs,Bridge.extract,dif_pos hπ]
  exact ht ⟨z,hπ⟩ (fun h₀ => hz (congrArg Subtype.val h₀))

/-- The computed scalar block gives the correct samples up to one
common unit, over the full retained modulus. -/
theorem logs_relative :
    ∃ t : ZMod (remaining n q C), IsUnit t ∧
      ∀ z ∈ Ω, logs D φ M h es fs ops (sample z) = t * W.log (D.alpha+z) :=
  hs.relative (H.scalar_relative hrec hα hn hK hs href es fs ops he hf hi)

variable [DecidableEq K] {G : Type*} [Field G] [Fintype G]

/-- The generated table passes the public verifier. -/
theorem verify (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs) :
    s.verify Ω D.alpha sample (logs D φ M h es fs ops) zs = true :=
  s.verify_relative hrec hα hn hK W sample _ (H.logs_relative hrec hα hn hK hs href
    es fs ops he hf hi) zs cover

/-- Conditional end-to-end correctness at the odd-operator interface.
A successful inner none proves that the input has no logarithm, and
a numeric answer is the least nonnegative exponent. -/
theorem run (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, s.run Ω D.alpha recover sample (logs D φ M h es fs ops) zs (f x) (f y) =
      some answer ∧ Correct x y answer :=
  s.run_relative hrec hα hn hK W sample _ (H.logs_relative hrec hα hn hK hs href
    es fs ops he hf hi) zs cover hG f x y hx hy

end HasLifts
end BinaryHermite.OddHecke
