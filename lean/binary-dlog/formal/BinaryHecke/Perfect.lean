import BinaryHecke.FinitePair
import BinaryHecke.SparseRows

/-!
# A perfect coefficient pairing for a sparse system

A certificate records the realization on the support, perfection after
scalar extension, and generation by the listed operators. All three
properties are preserved by restriction to covering sets of rows.
-/

namespace BinaryHecke.Sparse.System

open Duality

variable {R A T S F X Y I : Type*} [CommRing R] [CommRing A]
  [CommRing T] [Algebra R T] [Algebra R A] [AddCommGroup S]
  [Module A S] [Module T S] [Module R S] [IsScalarTower R A S]
  [IsScalarTower R T S] [SMulCommClass T A S] [Fintype F]

/-- The three properties required of the finite support system. -/
structure Perfect (U : System A F X Y I) (w : S →ₗ[A] A)
    (χ : T →ₐ[R] A) (v : I → T) where
  ev : Support.Realization U.frame w χ v
  hp : Function.Bijective (pair R T w)
  hv : Algebra.adjoin R (Set.range v) = ⊤

namespace Perfect

variable {U : System A F X Y I} {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}

/-- Transport a certificate to any presentation with the same rows. -/
def ofEq {U' : System A F X Y I} (H : U.Perfect w χ v) (he : U' = U) :
    U'.Perfect w χ v := he.symm ▸ H

/-- Remove rows outside a covering finite boundary. -/
def restrict {X' Y' : Type*} {test : X' → X} {sg : Y' → Y} (H : U.Perfect w χ v)
    (h : U.Covers test sg) : (U.restrictRows test sg).Perfect w χ v :=
  ⟨h.realization H.ev, H.hp, H.hv⟩

/-- The integral data are supplied by the finite Fourier calculation.
The action on the reduced module need not remain faithful. -/
def ofIntegral {S₀ J : Type*} [AddCommGroup S₀] [Module R S₀] [Module T S₀]
    [IsScalarTower R T S₀] [Module.Free R S₀] [Module.Finite R S₀]
    {w₀ : S₀ →ₗ[R] R} {u : J → T} {p : S₀ →ₗ[R] S} (H : IntegralData w₀ u v)
    (hp : IsBaseChange A p) (hact : ∀ t : T, ∀ x, t • p x = p (t • x))
    (hw : ∀ x, w (p x) = algebraMap R A (w₀ x))
    (E : Support.Realization U.frame w χ v) : U.Perfect w χ v :=
  ⟨E, (H.afterChange hp w hact hw).1, H.adjoin⟩

theorem normalized (H : U.Perfect w χ v) : ∃! f, Support.Normalized U.frame f :=
  H.ev.normalized_existsUnique H.hp H.hv

theorem tangent (H : U.Perfect w χ v) {f : F → A} (hf : Support.Normalized U.frame f) :
    ∃ e : Support.directions U.frame f ≃ₗ[A] derivations χ,
      ∀ z i, (e z).val (v i) = z.val.2 i :=
  H.ev.exists_tangentEquiv H.hp H.hv hf

end Perfect

end BinaryHecke.Sparse.System
