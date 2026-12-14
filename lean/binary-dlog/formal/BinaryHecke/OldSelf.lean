import BinaryHecke.OldSystem
import BinaryHecke.RootOrder

/-!
# Exact self-pairing of the integral old vector

If the spherical norm is a unit, the marked-level self-pairing generates
the kernel at the full prime-power precision. In particular it is a
unit times the prescribed power of the prime.
-/

namespace BinaryHecke.Old

open Parameters Dihedral

variable {n a s q N C p e : ℕ} [Fact p.Prime]

/-- The principal ideal formulation also gives an explicit unit factor. -/
theorem factor_of_kernel {x : ℤ_[p]}
    (h : RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) = Ideal.span {x}) :
    ∃ v : ℤ_[p], IsUnit v ∧ x = (p:ℤ_[p])^e * v := by
  obtain ⟨hne, hv⟩ := valuation_of_kernel h
  refine ⟨(PadicInt.unitCoeff hne).val, (PadicInt.unitCoeff hne).isUnit, ?_⟩
  rw [← hv, mul_comm]
  exact PadicInt.unitCoeff_spec hne

namespace PadicFlags

variable {u : ℤ_[p]ˣ} {E X H V : Type*} [Fintype E] [DecidableEq E]
    [Fintype X] [DecidableEq X] [Fintype H] [AddCommGroup V] [Module ℤ_[p] V]
    (P : PadicFlags q u E X H) (g : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (hhi : ¬p^(e+1) ∣ q^N-1)
    (hn : u^N = 1) (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4)
    (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p])) (W : Module.End ℤ_[p] V)
    (hw : Function.Involutive W)
    (hadj : ∀ x y, weighted P.w (ι (W x)) (ι y) = weighted P.w (ι x) (ι (W y)))
    {h f : V} (hdef : h = f - W f)
    (hsrc : ι f = P.F ∘ P.src) (hdst : ι (W f) = fun r => P.σ r * P.F (P.dst r))
    (hB : IsUnit (weighted P.b P.F P.F))

include hw hadj hdef hsrc hdst

theorem self_formula :
    weighted P.w (ι h) (ι h) =
      2 * ((q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1) * weighted P.b P.F P.F := by
  obtain ⟨hdiag, hcross⟩ := P.degeneracy ι W hsrc hdst
  rw [hdef]
  exact degeneracy_self ((weighted P.w).compl₁₂ ι ι) W hadj hw hdiag hcross

include g he hd hhi hn hu hB

theorem self_kernel :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {weighted P.w (ι h) (ι h)} := by
  have hp := (dvd_pow_self p he.ne').trans hd
  rw [P.self_formula ι W hw hadj hdef hsrc hdst,
    Ideal.span_singleton_mul_right_unit hB, Ideal.span_singleton_mul_left_unit (g.padic_two hp)]
  exact g.old_kernel he hd hhi hn hu

theorem self_exact :
    PadicInt.valuation (weighted P.w (ι h) (ι h)) = e :=
  (valuation_of_kernel (P.self_kernel g he hd hhi hn hu ι W hw hadj hdef hsrc hdst hB)).2

theorem self_unit :
    ∃ v : ℤ_[p], IsUnit v ∧ weighted P.w (ι h) (ι h) = (p:ℤ_[p])^e * v :=
  factor_of_kernel (P.self_kernel g he hd hhi hn hu ι W hw hadj hdef hsrc hdst hB)

end PadicFlags

namespace IntegralSystem

attribute [scoped instance] IntegralSystem.addS IntegralSystem.modS IntegralSystem.modT
  IntegralSystem.tower IntegralSystem.addV IntegralSystem.modV IntegralSystem.addD
  IntegralSystem.modD IntegralSystem.finE IntegralSystem.decE IntegralSystem.finX
  IntegralSystem.decX IntegralSystem.finH IntegralSystem.group IntegralSystem.act
  IntegralSystem.finG

variable {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    {g : Good n a s q N C} {he : 0 < e} {hd : p^e ∣ remaining n q C}
    (A : IntegralSystem g he hd T) (hhi : ¬p^(e+1) ∣ q^N-1)
    (hB : IsUnit (weighted A.P.b A.P.F A.P.F))

theorem self_formula :
    weighted A.P.w (A.ι (A.j A.h)) (A.ι (A.j A.h)) =
      2 * ((q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) (PadicCharacter.lift g he hd).u 1) *
        weighted A.P.b A.P.F A.P.F :=
  A.P.self_formula A.ι A.W A.involution A.reverse A.difference A.source A.target

include hhi hB

theorem self_kernel :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {weighted A.P.w (A.ι (A.j A.h)) (A.ι (A.j A.h))} :=
  A.P.self_kernel g he hd hhi (PadicCharacter.lift g he hd).period
    (PadicCharacter.lift g he hd).reduction A.ι A.W A.involution A.reverse
    A.difference A.source A.target hB

theorem self_exact :
    PadicInt.valuation (weighted A.P.w (A.ι (A.j A.h)) (A.ι (A.j A.h))) = e :=
  (valuation_of_kernel (A.self_kernel hhi hB)).2

theorem self_unit :
    ∃ v : ℤ_[p], IsUnit v ∧
      weighted A.P.w (A.ι (A.j A.h)) (A.ι (A.j A.h)) = (p:ℤ_[p])^e * v :=
  factor_of_kernel (A.self_kernel hhi hB)

end IntegralSystem
end BinaryHecke.Old
