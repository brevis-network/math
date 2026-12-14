import BinaryHecke.Weak
import BinaryHecke.GaloisArithmetic
import BinaryHecke.GaloisResidues

/-!
# Tame Artin reciprocity and the principal-divisor character

The remaining class field theory inputs concern group elements alone.
All equalities of Artin symbols are taken in the odd abelian quotient
of the geometric subgroup with quadratic constants. In the notation
of `GaloisArithmetic`, its relations are `killed π 1`, since setting
the distinguished generator to 1 leaves only commutators and pro-2
elements. In particular, the marked tame inertia has not been killed.

Weak approximation, the ray property, the eigenvalue of translation,
and the equality of the point values are proved from those inputs.
-/

namespace BinaryHecke.Weak

open Cocycle Residues GaloisBound Duality

variable {G Q Fun Div T H A : Type*} [Group G] [Group Q] [TopologicalSpace G]
  [CommGroup Fun] [AddCommGroup Div] [CommGroup H] [CommRing A]

/-- Lifts of arithmetic Frobenius, the global Artin map, and the local
symbols on residue units. Artin reciprocity supplies `principal` and
`inertia`. The geometric convention is that translation sends the
divisor of a function to that of its pullback by minus Q, and acts by
inverse conjugation on the Galois elements. -/
structure Reciprocity (π : G →* Q) (z : G) (r : Fun →* Four H)
    (pull : Fun → Fun) (div : Fun → Div) (pt : T → Div) where
  deck : G
  frob : T → G
  art : Div → G
  symbol : Four H → G
  div_mul : ∀ f g, div (f*g) = div f + div g
  kernel : ∀ D, π (art D) = 1
  local_kernel : ∀ a, π (symbol a) = 1
  points_kernel : ∀ x, π ((frob x)^2) = 1
  product : ∀ D E, art (D+E) * (art D * art E)⁻¹ ∈ killed π 1
  principal : ∀ f, art (div f) * symbol (r f) ∈ killed π 1
  inertia : ∃ a, z * (symbol a)⁻¹ ∈ killed π 1
  translate : ∀ f,
    art (div (pull f)) * (deck⁻¹ * art (div f) * deck)⁻¹ ∈ killed π 1
  points : ∀ x, art (pt x) * ((frob x)^2)⁻¹ ∈ killed π 1

variable {π : G →* Q} {z : G} {r : Fun →* Four H} {pull : Fun → Fun}
    {div : Fun → Div} {pt : T → Div}

namespace Reciprocity

variable (C : Reciprocity π z r pull div pt)

omit [TopologicalSpace G] in
private theorem conjugate_kernel {x h : G} (hx : π x=1) : π (h⁻¹*x*h)=1 := by
  rw [map_mul,map_mul,hx,mul_one,map_inv,inv_mul_cancel]

/-- A locally constant additive character gives a ray character on
divisors. Surjectivity on the marks makes the inertia value visible. -/
theorem descend {b : G → A} (hb : AddOn π b) (hc : IsLocallyConstant b)
    (h₂ : IsUnit (2:A)) (hz : π z=1) (hw : Function.Surjective r) :
    ∃ B : Div →+ A, (∀ D, B D = b (C.art D)) ∧
      (∀ f g, r f = r g → B (div f) = B (div g)) ∧
      (∀ f, B (div (pull f)) = b (C.deck⁻¹ * C.art (div f) * C.deck)) ∧
      (∀ x, B (pt x) = b ((C.frob x)^2)) ∧
      b z ∈ AddSubgroup.closure (Set.range (B ∘ div)) := by
  have ht (g : G) : b (g*1*g⁻¹)=0 := by rw [mul_one,mul_inv_cancel,hb.one]
  have eq := fun {x y : G} => hb.equal_on_class hc h₂ (map_one π) ht (x:=x) (y:=y)
  have he (D E : Div) : b (C.art (D+E)) = b (C.art D) + b (C.art E) := by
    rw [← hb _ _ (C.kernel D) (C.kernel E)]
    exact eq (C.kernel _) (by rw [map_mul,C.kernel,C.kernel,one_mul]) (C.product D E)
  let B : Div →+ A := {
    toFun := fun D => b (C.art D)
    map_add' := he
    map_zero' := by
      have h := he 0 0
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm) }
  have hrec (f : Fun) : B (div f) = -b (C.symbol (r f)) := by
    have h := hb.vanish hc h₂ (map_one π) ht (C.principal f)
    change b (C.art (div f) * C.symbol (r f)) = 0 at h
    rw [hb _ _ (C.kernel _) (C.local_kernel _)] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨B,fun _ => rfl,?_,?_,?_,?_⟩
  · intro f g hfg
    rw [hrec,hrec,hfg]
  · intro f
    exact eq (C.kernel _) (conjugate_kernel (C.kernel _)) (C.translate f)
  · intro x
    exact eq (C.kernel _) (C.points_kernel x) (C.points x)
  · obtain ⟨a,ha⟩ := C.inertia
    rw [eq hz (C.local_kernel a) ha]
    exact inertia_in_principal r hw (B ∘ div) (b ∘ C.symbol) hrec a

end Reciprocity

variable {ρA : G →* (M A)ˣ} {Dₐ : G → M A}

omit [TopologicalSpace G] in
private theorem inverse_conjugation (hD : Deriv ρA Dₐ)
    (htriv : ∀ g, π g = 1 → ρA g = 1) {unitQ η : Aˣ} {h x : G}
    (hη : η.val^2=unitQ.val) (hd : (ρA h).val=diag η) (hx : π x=1) :
    upper ρA Dₐ (h⁻¹*x*h) = (unitQ⁻¹).val * upper ρA Dₐ x := by
  have hh : ρA (h⁻¹*x*h) = 1 := htriv _ (Reciprocity.conjugate_kernel hx)
  apply unitQ.isUnit.mul_left_cancel
  rw [← mul_assoc,Units.mul_inv,one_mul,← hη,← hD.upper_conj _ _ hd hh]
  simp [mul_assoc]

namespace Evaluation

variable {K E R B : Type*} [Field K] [CharP K 2] [AddCommGroup E] [Fintype K]
  [CommRing R] [CommRing B] [Algebra R A] [Algebra R B]
  {q d k : ℕ} {D : Elliptic.Data q d E K} {a c : K} {W : Anti.Ordinary D a c}
  {r : Fun →* Four Kˣ} (V : Evaluation W r pull)
  {χ : B →ₐ[R] A} {σ : G →* (M B)ˣ} {unitQ : Aˣ}

include V in
/-- Direct version for any locally constant deformation. The trace lift
is irrelevant to the ray calculation itself. -/
theorem hrec_direct (hq : q=2^k) (hd : Even d) (hK : Fintype.card K=q^d)
    (C : Reciprocity π z r pull div pt) (hz : π z=1)
    (htriv : ∀ g, π g=1 → ρA g=1)
    (hD : Deriv ρA Dₐ) (hcoc : IsLocallyConstant (coc ρA Dₐ))
    (h₂ : IsUnit (2:A)) (huQ : (q:A)=unitQ.val) (η : Aˣ) (hη : η.val^2=unitQ.val)
    (hdiag : (ρA C.deck).val = diag η)
    (L : Kˣ → A) (log_mul : ∀ x y, L (x*y) = L x + L y) (log_onto : Function.Surjective L) :
    ∃ b : Div →+ A, Ray r pull q unitQ L (b ∘ div) ∧
      (∀ x, b (pt x) = upper ρA Dₐ ((C.frob x)^2)) ∧
      upper ρA Dₐ z ∈ AddSubgroup.closure (Set.range (b ∘ div)) := by
  have hchar : AddOn π (upper ρA Dₐ) :=
    fun g t hg _ => hD.upper_add g t (htriv g hg)
  have hc : IsLocallyConstant (upper ρA Dₐ) :=
    hcoc.comp (fun M => M 0 1)
  obtain ⟨b,hb,hfac,htrans,hpoints,hin⟩ := C.descend hchar hc h₂ hz (V.weak hq hd hK)
  refine ⟨b,?_,hpoints,hin⟩
  refine V.ray hq hd hK unitQ huQ L log_mul log_onto (b ∘ div) ?_ hfac ?_
  · intro f g
    simp only [Function.comp_apply,C.div_mul,map_add]
  · intro f
    rw [Function.comp_apply,Function.comp_apply,htrans,hb (div f)]
    exact inverse_conjugation hD htriv hη hdiag (C.kernel _)

include V in
/-- The reciprocity input of the local bridge. It holds for every
derivation, before asking whether that derivation generates a module.
The point identity is independent of the choice of arithmetic Frobenius
with the required exchange action and trace. -/
theorem hrec (hq : q=2^k) (hd : Even d) (hK : Fintype.card K=q^d)
    (C : Reciprocity π z r pull div pt) (hz : π z=1)
    (htriv : ∀ g, π g=1 → ρA g=1)
    (hA : ∀ g, (σ g).val.map χ = (ρA g).val)
    (hdet : ∀ g, ∃ t : R, (σ g).val.det = algebraMap R B t)
    (hcont : ∀ δ : derivations χ, IsLocallyConstant (coc ρA (Differentiate.matrix σ δ.val)))
    (h₂ : IsUnit (2:A)) (huQ : (q:A)=unitQ.val) (η : Aˣ) (hη : η.val^2=unitQ.val)
    (hdiag : (ρA C.deck).val = diag η) (u : Rˣ) (w : T → B)
    (hpt : ∀ x, (ρA (C.frob x)).val=swap A ∧ w x=u.val • (σ (C.frob x)).val.trace)
    (L : Kˣ → A) (log_mul : ∀ x y, L (x*y) = L x + L y) (log_onto : Function.Surjective L) :
    ∀ δ : derivations χ, ∃ b : Div →+ A, Ray r pull q unitQ L (b ∘ div) ∧
      (∀ x g, (ρA g).val = swap A → w x = u.val • (σ g).val.trace →
        b (pt x) = upper ρA (Differentiate.matrix σ δ.val) (g^2)) ∧
      upper ρA (Differentiate.matrix σ δ.val) z ∈ AddSubgroup.closure (Set.range (b ∘ div)) := by
  intro δ
  have hD := Differentiate.derivative (mem_derivations.mp δ.property) hA hdet
  obtain ⟨b,hray,hpoints,hin⟩ := V.hrec_direct hq hd hK C hz htriv hD (hcont δ)
    h₂ huQ η hη hdiag L log_mul log_onto
  refine ⟨b,hray,?_,hin⟩
  · intro x g hg he
    obtain ⟨hx,hv⟩ := hpt x
    have hs := congrArg (fun v : B => (u⁻¹).val • v) (hv.symm.trans he)
    simp only [smul_smul,Units.inv_mul,one_smul] at hs
    rw [hpoints,hD.upper_sq _ hx,hD.upper_sq _ hg,Differentiate.trace,Differentiate.trace,hs]

end Evaluation

end BinaryHecke.Weak
