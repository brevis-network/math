import BinaryHecke.Spectrum
import BinaryHecke.KummerBridge
import BinaryHecke.WeakLocal
import BinaryHecke.OldSystem

/-!
# Two arithmetic inputs to the same finite matrix

The first interface uses class field theory on the quadratic-constant
cover. It needs the local product identity only on the horizontal
functions. The second uses the split-origin bound, Kummer extensions and
the Weil product. The integral trace and sparse matrix are shared.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K E : Type*} [Field K] [CharP K 2] [Fintype K] [AddCommGroup E]
  {D : Elliptic.Data q N E K} {c₀ c₁ : K}

/-- The geometric hypotheses. In each constructor the last two indices
are the deck generator and the rational Frobenius lifts. No projected
logarithm is part of this input. -/
inductive Geometry (n : ℕ) (χ : PadicCharacter p e N s) (π : G →* DihedralGroup N)
    (D : Elliptic.Data q N E K) (z : G) (degree : G → ZMod p) :
    G → (D.twist → G) → Prop
  | ray {J : Type} [AddCommGroup J] [Fintype J] {rep : ℤ × J → G}
      (art : Artin π z degree rep) (bound : Fintype.card J ≤ (q+1)^2)
      (R : Weak.Local.Symbols D π z) : Geometry n χ π D z degree R.deck R.frob
  | radical {J B Ω : Type} [Fintype J] [Group B] [CommGroup Ω] [MulDistribMulAction G Ω]
      {πK : G →* B} {o : G} (split : SplitOrigin π z o degree J)
      (bound : Fintype.card J ≤ (q+1)^2)
      (R : KummerEvidence πK (χ.over π (ZMod (p^e))) z q n (horizontalUnit D) Ω) :
      Geometry n χ π D z degree R.deck R.frob

variable {T S : Type*} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [T2Space T] [ContinuousSMul ℤ_[p] T]
  [Field S] [TopologicalSpace S] [T2Space S] [Algebra ℤ_[p] S]
  [ContinuousAdd S] [ContinuousSMul ℤ_[p] S]
  {π : G →* DihedralGroup N} {aug : T →ₐ[ℤ_[p]] ℤ_[p]}
  {I F X Y V : Type*} [Fintype F] [AddCommGroup V] [Module ℤ_[p] V] [Module T V]
  [IsScalarTower ℤ_[p] T V] [Module (ZMod (p^e)) V] [SMulCommClass T (ZMod (p^e)) V]
  [IsScalarTower ℤ_[p] (ZMod (p^e)) V]
  {w : V →ₗ[ZMod (p^e)] ZMod (p^e)} {v : I → T}
  {sys : Sparse.System (ZMod (p^e)) F X Y I}
  {z f deck : G} {degree : G → ZMod p} {frob : D.twist → G} {Y₀ J₀ : Type*}

/-- From the characteristic-zero spectrum, the two integral certificates
and either reciprocity argument, derive all properties of a component.
In particular the rank and the scale are conclusions. -/
theorem of_spectrum
    (P : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hK : Fintype.card K = q^N) (W : Projection K (q^N-1) (remaining n q C))
    (model : Anti.Ordinary D c₀ c₁) (φ : D.twist → I)
    (hpair : sys.Perfect w ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug) v)
    (old : Old.Certificate P he hd aug)
    (hπ : Function.Surjective π) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (geo : Geometry n (PadicCharacter.lift P he hd) π D z degree deck frob)
    (hturn : π deck = r 1) (hpoint : ∀ x, π (frob x) = sr 0)
    (spec : Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y₀ J₀) :
    Component sys φ (ZMod.castHom hd (ZMod (p^e)) ∘ target D W) := by
  have : Module.Finite ℤ_[p] T := old.finite
  let H := spec.satake
  obtain ⟨τ,u,hcont,ht,hold,hτ,hu⟩ := H.descend P he hd
  have hdet (g : G) : ∃ x : ℤ_[p], (TraceLift.productRep spec.rep g).val.det =
      (TraceLift.joint spec.eigen).toRingHom (algebraMap ℤ_[p] T x) := ⟨_,H.determinant g⟩
  have h₀ := H.determinant_one hturn
  have hpt (x : D.twist) := And.intro (hpoint x) (hu x)
  cases geo with
  | ray art bound R =>
    let U := Weak.Model.evaluation model P.q_power
    exact padic_component P he hd hK W φ hpair old.annihilator _ H.injective _
      hcont ht hold hdet _ _ hτ art bound hπ hf hwild U (R.horizontal U P.q_power)
      (R.reciprocity U) hturn h₀ u hpt
  | radical split bound R =>
    exact padic_kummer_component P he hd hK W φ hpair old.annihilator _ H.injective _
      hcont ht hold hdet _ _ hτ split bound hπ hf hwild R hturn h₀ u hpt

end BinaryHecke.Bridge
