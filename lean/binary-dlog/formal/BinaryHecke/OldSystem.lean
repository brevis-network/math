import BinaryHecke.OldPadic
import BinaryHecke.AllOperators
import BinaryHecke.GaloisParameters

/-!
# Integral old system and congruence certificate

The integral coefficient pairing supplies multiplicity one on the entire
operator algebra. The primitive flag test provides the linear functional
needed to recover the unique augmentation from its bounded eigenvalues.
-/

namespace BinaryHecke.Old

open Parameters Duality Dihedral
open scoped BinaryHecke.LocalParameters

variable {n a s q N C p e : ℕ} [Fact p.Prime]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T]

/-- Geometric data for an integral old system. The scalar character of
the operator algebra and the bound on its congruence ideal are outputs.
All finite indices and auxiliary modules are in the first universe. -/
structure IntegralSystem (g : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (T : Type*) [CommRing T] [Algebra ℤ_[p] T] where
  S : Type
  [addS : AddCommGroup S]
  [modS : Module ℤ_[p] S]
  [modT : Module T S]
  [tower : IsScalarTower ℤ_[p] T S]
  I : Type
  J : Type
  v : I → T
  d : J → T
  w : S →ₗ[ℤ_[p]] ℤ_[p]
  integral : IntegralData w d v
  h : S
  values : I → ℤ_[p]
  old : ∀ i, v i • h = values i • h
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℤ_[p] V]
  D : Type
  [addD : AddCommGroup D]
  [modD : Module ℤ_[p] D]
  E : Type
  [finE : Fintype E]
  [decE : DecidableEq E]
  X : Type
  [finX : Fintype X]
  [decX : DecidableEq X]
  H : Type
  [finH : Fintype H]
  P : PadicFlags q (PadicCharacter.lift g he hd).u E X H
  G : Type
  [group : Group G]
  [act : MulAction G E]
  [finG : Fintype G]
  small : Fintype.card G ≤ q^C
  j : S →ₗ[ℤ_[p]] V
  ι : V →ₗ[ℤ_[p]] (E → ℤ_[p])
  indicators : ∀ z : E, orbitIndicator G z ∈ ι.range
  weights : ∀ (k : G) z, P.w (k • z) = P.w z
  central : ∀ (k : G) z, ι (j h) (k • z) = ι (j h) z
  adjoint : ∀ i x y, weighted P.w (ι (j (v i • x))) (ι (j y)) =
    weighted P.w (ι (j x)) (ι (j (v i • y)))
  C₀ : V →ₗ[ℤ_[p]] D
  W : Module.End ℤ_[p] V
  T₂ : Module.End ℤ_[p] V
  T₃ : Module.End ℤ_[p] V
  cusp : ∀ z, C₀ z = 0 → W z = -z → z ∈ j.range
  involution : Function.Involutive W
  commute : ∀ z, W ((T₂-T₃) z) = (T₂-T₃) (W z)
  constant : ∀ z, C₀ (T₂ z) = C₀ (T₃ z)
  reverse : ∀ x y, weighted P.w (ι (W x)) (ι y) = weighted P.w (ι x) (ι (W y))
  auxiliary : ∀ x y, weighted P.w (ι ((T₂-T₃) x)) (ι y) =
    weighted P.w (ι x) (ι ((T₂-T₃) y))
  f : V
  difference : j h = f - W f
  source : ι f = P.F ∘ P.src
  target : ι (W f) = fun r => P.σ r * P.F (P.dst r)
  two : T₂ (j h) = eigen (q:ℤ_[p]) (PadicCharacter.lift g he hd).u 2 • j h
  three : T₃ (j h) = eigen (q:ℤ_[p]) (PadicCharacter.lift g he hd).u 3 • j h

/-- The given augmentation has the values of a signed integral old
system on the bounded set of generators. -/
def Certificate (g : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (χ : T →ₐ[ℤ_[p]] ℤ_[p]) : Prop :=
  ∃ A : IntegralSystem g he hd T, ∀ i, χ (A.v i) = A.values i

attribute [local instance] IntegralSystem.addS IntegralSystem.modS IntegralSystem.modT
  IntegralSystem.tower IntegralSystem.addV IntegralSystem.modV IntegralSystem.addD
  IntegralSystem.modD IntegralSystem.finE IntegralSystem.decE IntegralSystem.finX
  IntegralSystem.decX IntegralSystem.finH IntegralSystem.group IntegralSystem.act
  IntegralSystem.finG

variable {g : Good n a s q N C} {he : 0 < e} {hd : p^e ∣ remaining n q C}
  {χ : T →ₐ[ℤ_[p]] ℤ_[p]}

namespace IntegralSystem

variable (A : IntegralSystem g he hd T)

/-- Values at the bounded generators uniquely determine the character. -/
theorem character_ext {ψ : T →ₐ[ℤ_[p]] ℤ_[p]} (hχ : ∀ i, χ (A.v i) = A.values i)
    (hψ : ∀ i, ψ (A.v i) = A.values i) : χ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top A.integral.adjoin
  rintro _ ⟨i,rfl⟩
  exact (hχ i).trans (hψ i).symm

/-- The first coefficient of the old vector is a unit. Its eigenvalues
extend to a unique character satisfying the integral congruence bound. -/
theorem character :
    IsUnit (A.w A.h) ∧ ∃! χ : T →ₐ[ℤ_[p]] ℤ_[p], (∀ i, χ (A.v i) = A.values i) ∧
      ∀ t ∈ Module.annihilator T (Cotangent.I χ),
        algebraMap ℤ_[p] (ZMod (p^e)) (χ t) = 0 := by
  have hp := (dvd_pow_self p he.ne').trans hd
  obtain ⟨z, hz⟩ := A.P.primitive g hp A.G A.small A.ι A.indicators A.weights A.central
    A.W A.difference A.source A.target
  let b := (weighted A.P.w).compl₁₂ A.ι A.ι
  let L := (b.flip z).comp A.j
  have hz' : IsUnit (L A.h) := hz
  obtain ⟨hw, χ, ⟨hχ, heig, hline⟩, _⟩ := A.integral.oldCharacter L hz' A.values A.old
  refine ⟨hw, χ, ⟨hχ, ?_⟩, fun _ hψ => A.character_ext hψ.1 hχ⟩
  obtain ⟨hdiag, hcross⟩ := A.P.degeneracy A.ι A.W A.source A.target
  have ha := adjoint_of_generators (b.compl₁₂ A.j A.j) (Algebra.lsmul ℤ_[p] ℤ_[p] A.S)
    A.v A.integral.adjoin A.adjoint
  refine padic_old_line_bound g he hd (PadicCharacter.lift g he hd).reduction b A.j ha A.C₀
    A.W (A.T₂ - A.T₃) A.cusp A.involution A.commute (difference_kills _ _ _ A.constant)
    A.reverse A.auxiliary hline heig A.difference hdiag hcross ?_ hz
  rw [LinearMap.sub_apply, A.two, A.three, sub_smul]

include A in
theorem exists_certificate : ∃ χ : T →ₐ[ℤ_[p]] ℤ_[p], Certificate g he hd χ := by
  obtain ⟨_, χ, ⟨hχ, _⟩, _⟩ := A.character
  exact ⟨χ, A, hχ⟩

end IntegralSystem

namespace Certificate

theorem finite (h : Certificate g he hd χ) : Module.Finite ℤ_[p] T := by
  obtain ⟨A, _⟩ := h
  exact A.integral.finite

theorem free (h : Certificate g he hd χ) : Module.Free ℤ_[p] T := by
  obtain ⟨A, _⟩ := h
  exact A.integral.free

theorem annihilator (h : Certificate g he hd χ) :
    ∀ t ∈ Module.annihilator T (Cotangent.I χ),
      algebraMap ℤ_[p] (ZMod (p^e)) (χ t) = 0 := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨_, ψ, ⟨hψ, hv⟩, _⟩ := A.character
  rwa [A.character_ext hA hψ]

theorem rank_one (h : Certificate g he hd χ)
    (hdim : Module.finrank (ZMod p)
      (derivations ((Algebra.ofId ℤ_[p] (ZMod p)).comp χ)) ≤ 1) :
    Nonempty (derivations ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp χ)
      ≃ₗ[ZMod (p^e)] ZMod (p^e)) := by
  let : Module.Finite ℤ_[p] T := h.finite
  exact Cotangent.rank_one (ZMod p) _ χ (LocalParameters.residue_surjective p)
    (LocalParameters.residue_jacobson p) hdim h.annihilator

end Certificate
end BinaryHecke.Old
