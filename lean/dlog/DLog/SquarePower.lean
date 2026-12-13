import DLog.AdaptiveBits

/-!
# A common input scale for square theta evaluation

An explicit power suffices for each field of the converted request and
the actual adaptive schedule. This gives one interface for a charge that
uses both the binary payload and the requested numerical precision.
-/

namespace DLog.SquarePower

open Matrix
open SquareBits (query)
open PairRows (Entries Coordinates Height)
open PairPayload (payload)
open AdaptiveBits (actual)

section Powers

variable {x n P t a b H J : ℕ}

private structure Power (x a H : ℕ) : Prop where
  base : 9 ≤ x
  le : a ≤ x ^ H

private theorem Power.const (hx : 9 ≤ x) (ha : a ≤ 9^H) : Power x a H :=
  ⟨hx, ha.trans (Nat.pow_le_pow_left hx _)⟩

private theorem Power.one (hx : 9 ≤ x) : Power x 1 0 := .const hx (by decide)
private theorem Power.two (hx : 9 ≤ x) : Power x 2 1 := .const hx (by decide)
private theorem Power.three (hx : 9 ≤ x) : Power x 3 1 := .const hx (by decide)
private theorem Power.four (hx : 9 ≤ x) : Power x 4 1 := .const hx (by decide)
private theorem Power.twelve (hx : 9 ≤ x) : Power x 12 2 := .const hx (by decide)

private theorem Power.lift (ha : Power x a H) (h : H ≤ J) : Power x a J :=
  ⟨ha.base, ha.le.trans (Nat.pow_le_pow_right (by have := ha.base; omega) h)⟩

private theorem Power.add (ha : Power x a H) (hb : Power x b J) :
    Power x (a + b) (max H J + 1) := by
  have h₁ := (ha.lift (le_max_left H J)).le
  have h₂ := (hb.lift (le_max_right H J)).le
  refine ⟨ha.base, ?_⟩
  rw [pow_succ]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by have := ha.base; omega)

private theorem Power.mul (ha : Power x a H) (hb : Power x b J) :
    Power x (a * b) (H + J) :=
  ⟨ha.base, by rw [pow_add]; exact Nat.mul_le_mul ha.le hb.le⟩

private theorem Power.det (hn : Power x n 1) (h : Power x a H) :
    Power x (PairRows.detBits n a) (H + 5) :=
  (((hn.add ((h.mul hn).mul hn)).add h).mul hn).lift (by omega)

private theorem Power.mass (hn : Power x n 1) (hm : Power x a 1) (he : Power x b H) :
    Power x (PairRows.massBits n a b) (H + 16) := by
  have h₁ := Power.one hn.base
  have h₂ := Power.two hn.base
  have h₄ := Power.four hn.base
  have hg := hm.mul ((he.add he).add h₁)
  have hl : Power x (PairRows.leftBits n a b) (H + 12) :=
    (hn.mul (((h₄.mul (hn.det hg)).add he).add h₁)).lift (by omega)
  exact ((((h₁.add (hn.add hm)).add (h₂.mul hl)).add h₂).mul hn).lift (by omega)

open SquareBits (gramBits centerBits projectedBits offsetBits scalarBits rootBits
  basisBits shiftBits frequencyBits requestBits dataBits payloadBits)
open AdaptiveBits (denominatorBits geometricMass polyDepth work)

private theorem geometry_power (hn : Power x n 1) (hp : Power x P 1) (ht : Power x t 1) :
    Power x (scalarBits n P) 21 ∧
    Power x (rootBits n P t) 19 ∧ Power x (basisBits n P t) 22 ∧
    Power x (shiftBits n P t) 25 ∧ Power x (frequencyBits n P t) 31 ∧
    Power x (requestBits n P t) 40 ∧ Power x (payloadBits n P t) 37 := by
  have h₁ := Power.one hn.base
  have h₂ := Power.two hn.base
  have h₃ := Power.three hn.base
  have h₄ := Power.four hn.base
  have h₁₃ : Power x 13 2 := .const hn.base (by decide)
  have h₄₈ : Power x 48 2 := .const hn.base (by decide)
  have hg : Power x (gramBits P) 4 := hp.mul ((hp.add hp).add h₁)
  have hc : Power x (centerBits n P) 13 := hn.mul (((h₄.mul (hn.det hg)).add hg).add h₁)
  have hj : Power x (projectedBits n P) 16 := hn.mul ((hp.add hc).add h₁)
  have ho : Power x (offsetBits n P) 18 := (hp.add hj).add h₁
  have hr : Power x (rootBits n P t) 19 := (ht.add (hn.mass hp hp)).add h₂
  have hb : Power x (basisBits n P t) 22 := ((h₄₈.mul (hn.det hg)).add (h₂.mul hr)).add h₁₃
  have hs : Power x (shiftBits n P t) 25 := hn.mul ((hb.add hc).add h₁)
  have hv : Power x (frequencyBits n P t) 31 :=
    hn.mul (((h₄.mul (hn.det hb)).add hg).add h₁)
  have he : Power x (dataBits n P t) 32 := (hb.add hs).add hv
  exact ⟨hp.mul ((ho.add ho).add h₁), hr, hb, hs, hv, (ht.add (hn.mass hn hb)).add h₄,
    hn.mul ((hn.add h₂).mul ((h₂.mul he).add h₃))⟩

private theorem adaptive_power (hn : Power x n 1) (hb : Power x a 22)
    (hc : Power x b 25) (ht : Power x t 40) :
    Power x (denominatorBits n a b) 27 ∧ Power x (geometricMass n a) 39 ∧
    Power x (polyDepth n (denominatorBits n a b) (geometricMass n a) t) 47 ∧
    Power x (work n (denominatorBits n a b) (geometricMass n a) t) 91 ∧
    Power x (work n (denominatorBits n a b) (geometricMass n a) t + n + 4) 93 := by
  have h₁ := Power.one hn.base
  have h₂ := Power.two hn.base
  have h₃ := Power.three hn.base
  have h₄ := Power.four hn.base
  have h₁₂ := Power.twelve hn.base
  have hq : Power x (denominatorBits n a b) 27 := (((hb.add h₁).mul hn).mul hn).add (hc.mul hn)
  have hu : Power x (geometricMass n a) 39 := hn.add (hn.mass hn hb)
  have hg := (hn.add (h₃.mul hu)).add h₁₂
  have hi : Power x (AdaptiveBits.initial n (geometricMass n a) t) 45 :=
    (ht.add (h₄.mul hg)).add hu
  have hj : Power x (polyDepth n (denominatorBits n a b) (geometricMass n a) t) 47 :=
    h₂.mul ((h₃.add (h₂.mul hq)).add hi)
  have hw : Power x (work n (denominatorBits n a b) (geometricMass n a) t) 91 :=
    ht.add ((hj.add h₄).mul hg)
  exact ⟨hq, hu, hj, hw, (hw.add hn).add h₄⟩

end Powers

variable {x d : ℕ} {ι : Type} [Fintype ι] {F : Matrix ι (Fin d) ℚ}

/-- All exponents are constants independent of the input and the requested
precision. The three geometry fields use one common height for convenience. -/
structure Uniform (F : Matrix ι (Fin d) ℚ) (a ξ : ι → ℚ) (t x : ℕ) : Prop where
  det : (query F a ξ t).B.det ≠ 0
  delta : Height (SquareShift.delta F a) (x^21)
  turn : Height (SquareShift.turn F a ξ) (x^21)
  root : SquareTheta.precision F a t ≤ x^19
  basis : Entries (query F a ξ t).B (x^32)
  shift : Coordinates (query F a ξ t).c (x^32)
  frequency : Coordinates (query F a ξ t).ν (x^32)
  payload : PairPayload.payload (query F a ξ t).B (query F a ξ t).c (query F a ξ t).ν ≤ x^37
  request : (query F a ξ t).p ≤ x^40
  denominator : (actual (query F a ξ t)).Q ≤ 2^(x^27)
  mass : (actual (query F a ξ t)).u ≤ x^39
  depth : (actual (query F a ξ t)).J ≤ x^47
  working : (actual (query F a ξ t)).p ≤ x^91
  phase : (actual (query F a ξ t)).p + d + 4 ≤ x^93

theorem uniform (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (t : ℕ)
    (hx : 9 ≤ x) (hd : d ≤ x) (hp : payload F a ξ ≤ x) (ht : t ≤ x) :
    Uniform F a ξ t x := by
  have hn : Power x d 1 := ⟨hx, by rwa [pow_one]⟩
  have hP : Power x (payload F a ξ) 1 := ⟨hx, by rwa [pow_one]⟩
  have hT : Power x t 1 := ⟨hx, by rwa [pow_one]⟩
  obtain ⟨ha, hr, hB, hc, hν, hp', hd'⟩ := geometry_power hn hP hT
  obtain ⟨hQ, hu, hj, hw, hφ⟩ := adaptive_power hn hB hc hp'
  obtain ⟨g, s⟩ := AdaptiveBits.combined hf a ξ t
  exact ⟨SquareTheta.det_ne_zero hf a t, g.delta.mono ha.le, g.turn.mono ha.le,
    g.root.trans hr.le, g.basis.mono (hB.lift (by decide : 22 ≤ 32)).le,
    fun i => (g.shift i).mono (hc.lift (by decide : 25 ≤ 32)).le,
    fun i => (g.frequency i).mono (hν.lift (by decide : 31 ≤ 32)).le,
    g.payload.trans hd'.le, g.request.trans hp'.le,
    s.denominator.trans (Nat.pow_le_pow_right (by decide) hQ.le), s.geometric.trans hu.le,
    s.depth.trans hj.le, s.working.trans hw.le, s.phase.trans hφ.le⟩

theorem block_uniform {k m : ℕ} {F : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin d) ℚ}
    (hf : Function.Injective F.mulVec) (a ξ : Fin k ⊕ Fin m → ℚ) (t : ℕ)
    (hx : 9 ≤ x) (hd : k + d ≤ x) (hp : payload F a ξ ≤ x) (ht : t ≤ x) :
    Uniform (F.submatrix id finSumFinEquiv.symm) a ξ t x :=
  uniform (PairReference.reorder_injective hf finSumFinEquiv.symm) a ξ t hx hd
    ((SquareBits.payload_reorder F finSumFinEquiv.symm a ξ).trans_le hp) ht

end DLog.SquarePower
