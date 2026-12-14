import BinaryCM.FixedPoint
import BinaryCM.Gauss

/-! Reduction of the two conjugate complex multiplications. -/
noncomputable section
namespace BinaryCM.Transfer

open Polynomial IsLocalRing

variable {K : Type*} [Field K] {R : ValuationSubring K}
  [CharP (ResidueField R) 2] [Infinite (ResidueField R)]

theorem maps_down {F G : Pair K} {e : ℕ} {a μ ν : R}
    (ha : (residue R a)^3 ≠ 1) (hμ : residue R μ = 0) (hν : residue R ν = 1)
    (hf : F.Good (2^e) ((μ:K)^2)) (hg : G.Good (2^e) ((ν:K)^2))
    (cf : F.Commutes (2^e) (a:K)) (cg : G.Commutes (2^e) (a:K))
    (cop : G.Composes F e (a:K)) :
    ∃ (U : Pair R) (V : Pair (ResidueField R)),
      U.map R.subtype = F ∧ U.Good (2^e) (μ^2) ∧
      (U.map (residue R)).Good (2^e) 0 ∧ V.Good (2^e) 1 ∧
      (U.map (residue R)).Commutes (2^e) (residue R a) ∧
      V.Composes (U.map (residue R)) e (residue R a) := by
  have h1 : F.Good (2^e) (R.subtype (μ^2)) := by rw [map_pow]; exact hf
  have h2 : G.Good (2^e) (R.subtype (ν^2)) := by rw [map_pow]; exact hg
  obtain ⟨U,hU,hu⟩ := Pair.Good.lift_valuationSubring (h := μ^2) (a := a) h1 cf ha
  obtain ⟨V,hV,hv⟩ := Pair.Good.lift_valuationSubring (h := ν^2) (a := a) h2 cg ha
  have hf' := good_map (residue R) hu
  have hg' := good_map (residue R) hv
  rw [map_pow, hμ, zero_pow (by decide : 2 ≠ 0)] at hf'
  rw [map_pow, hν, one_pow] at hg'
  refine ⟨U, V.map (residue R), hU, hu, hf', hg', ?_, ?_⟩
  · apply commutes_map residue_surjective
    apply commutes_lift (IsFractionRing.injective R K)
    change (U.map R.subtype).Commutes (2^e) (a:K)
    rwa [hU]
  · apply composes_map residue_surjective
    apply composes_lift (IsFractionRing.injective R K)
    change (V.map R.subtype).Composes (U.map R.subtype) e (a:K)
    rwa [hU,hV]

omit [CharP (ResidueField R) 2] [Infinite (ResidueField R)] in
theorem fixed_down {F : Pair R} {u : R}
    (hu : (F.map R.subtype).p.eval (u:K) =
          (u:K) * (F.map R.subtype).d.eval (u:K)) :
    (F.map (residue R)).p.eval (residue R u) =
        residue R u * (F.map (residue R)).d.eval (residue R u) := by
  have h : F.p.eval u = u * F.d.eval u := by
    apply IsFractionRing.injective R K
    change R.subtype _ = R.subtype _
    rw [map_mul, ← eval_map_apply, ← eval_map_apply]
    exact hu
  simp only [Pair.map, eval_map_apply, h, map_mul]

end BinaryCM.Transfer

