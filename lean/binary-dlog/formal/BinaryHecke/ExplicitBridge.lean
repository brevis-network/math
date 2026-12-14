import BinaryHecke.ExplicitReadout
import BinaryHecke.KummerGeometry

/-!
# An explicit readout component for the finite matrix

The arithmetic inputs are actions on roots of a prescribed family of
functions, their values on the rational lifts, and the point count for
unramified covers. These inputs mention neither a logarithm nor a
first variation. The main interface allows arbitrary even cover degree
and arbitrary square constant-field size subject to the displayed unit
tests and Frobenius identities.
-/

noncomputable section

namespace BinaryHecke.Bridge

open Explicit Dihedral DihedralGroup Cocycle GaloisBound Residues

variable {r₀ d q m p : ℕ} [NeZero d]
  {E K G Ω J : Type*} [AddCommGroup E] [Field K] [Group G] [TopologicalSpace G]
  [CommGroup Ω] [MulDistribMulAction G Ω] {π : G →* DihedralGroup d} {z f : G}
  {u : (ZMod r₀)ˣ} {test : {x : E // x ≠ 0} → Kˣ}

/-- Field-level data. The fixed roots are those of the degree-two
functions in ExplicitCharacter. The map μ is exponentiation by the
primitive root fixing the orientation of the chosen tame generator.
The map δ is degree divided by two at this coefficient precision.
The image of Fᵈ on a radical is given by the residue-field power at
the corresponding regular point. -/
structure ExplicitEvidence (π : G →* DihedralGroup d) (z : G) (u : (ZMod r₀)ˣ)
    (q : ℕ) (test : {x : E // x ≠ 0} → Kˣ)
    (Ω : Type*) [CommGroup Ω] [MulDistribMulAction G Ω] where
  roots : Explicit.Symbols π z (u^2) Ω
  deck : G
  frob : E → G
  δ : G → ZMod r₀
  continuous : IsLocallyConstant δ
  degree : ∀ g t, δ (g*t) = δ g + δ t
  inertia : δ z = 0
  unit : ∀ x, δ ((frob x)^2) = 1
  embed : Kˣ →* Ω
  μ : ZMod r₀ → Kˣ
  exponential : ∀ x y, μ (x+y) = μ x * μ y
  compatible : ∀ x, roots.ζ x = embed (μ x)
  value : E → ZMod d → Kˣ
  ratio : Ratio q test value
  start : ∀ j, value 0 j = 1
  spec : ∀ x j, ((frob x)^d) • roots.t j =
    embed ((value x j)^((q^d-1)/r₀)) * roots.t j

variable [Fintype J] [Fintype K] [NeZero r₀]
  {degree : G → ZMod p} {hu : u^d = 1}

/-- All nonzero rational lifts use one unit with no size or field
presentation restrictions beyond the stated arithmetic assumptions. -/
theorem ExplicitEvidence.readout (X : ExplicitEvidence π z u q test Ω)
    (H : SplitOrigin π z ((X.frob 0)^2) degree J)
    {D : G → M (ZMod r₀)} (hD : Deriv (inflate π u hu) D)
    (hc : IsLocallyConstant (coc (inflate π u hu) D))
    (hf : π f = r 2) (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hpt : ∀ x, π (X.frob x) = sr 0)
    (hq : (u^2).val = (q : ZMod r₀))
    (h₁ : IsUnit ((q : ZMod r₀)-1)) (h₄ : IsUnit ((q : ZMod r₀)^4-1))
    (h₂ : IsUnit (2 : ZMod r₀))
    (hsmall : ∀ t : ℕ, 0 < t → t ≤ Fintype.card J → IsUnit (t : ZMod r₀))
    (hd : d = 2*m) (hm : IsUnit (m : ZMod r₀))
    (hK : Fintype.card K = q^d) (hr : r₀ ∣ q^d-1)
    (hz : IsUnit (upper (inflate π u hu) D z))
    (L : Kˣ → ZMod r₀) (hL : ∀ x y, L (x*y) = L x + L y) (onto : Function.Surjective L) :
    ∃ b : ZMod r₀, IsUnit b ∧ ∀ x : {x : E // x ≠ 0},
      pairValue (dtrace D ∘ X.frob) x.val = b * L (test x) := by
  have hμ : Function.Injective X.μ := by
    intro a b he
    apply X.roots.injective
    rw [X.compatible, X.compatible, he]
  obtain ⟨L₀,h₀,onto₀,hpow⟩ := KummerRadical.finite_log hμ X.exponential (by rw [hK]) hr
  have hspec (x : E) (j : ZMod d) : ((X.frob x)^d) • X.roots.t j =
      X.roots.ζ (L₀ (X.value x j)) * X.roots.t j := by
    rw [X.spec, X.compatible, hpow]
  have pts : Explicit.Points π z X.frob X.δ :=
    ⟨hpt, X.continuous, X.degree, X.inertia, X.unit⟩
  obtain ⟨a,ha,hlog⟩ := Reciprocity.change_log h₀ onto₀ hL onto
  refine ⟨_, (h₂.mul hz).mul ha, fun x => ?_⟩
  rw [Explicit.readout X.roots pts H hD hc hf hwild hq h₄ h₂ hsmall hd hm h₁ h₀
    X.ratio X.start hspec x, hlog, ← mul_assoc]

section Component

variable {R T I : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [Algebra R (ZMod r₀)] [Fact p.Prime] [Algebra R (ZMod p)]
  {F X Y S : Type*} [Fintype F] [AddCommGroup S] [Module R S] [Module T S]
  [IsScalarTower R T S] [Module (ZMod r₀) S] [SMulCommClass T (ZMod r₀) S]
  [IsScalarTower R (ZMod r₀) S] [IsNoetherianRing R] [Module.Finite R T]
  {aug : T →ₐ[R] R} {v : I → T} {w : S →ₗ[ZMod r₀] ZMod r₀}
  {sys : Sparse.System (ZMod r₀) F X Y I} {ρ : G →* (M (ZMod p))ˣ}
  {qbar : (ZMod p)ˣ} {s : G} {points : I → G} {weights : I → R} {τ : G → T}
  {φ : E → I} {t : E → ZMod r₀}

/-- The characteristic-zero trace can be realized directly at each
precision. The coefficient algebra need not be decomposed into factors. -/
theorem direct_explicit_component
    (X₀ : ExplicitEvidence π z u q test Ω)
    (split : SplitOrigin π z ((X₀.frob 0)^2) degree J)
    (hpair : sys.Perfect w ((Algebra.ofId R (ZMod r₀)).comp aug) v)
    (hs : Function.Surjective (algebraMap R (ZMod p)))
    (hj : RingHom.ker (algebraMap R (ZMod p)) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ a ∈ Module.annihilator T (Cotangent.I aug), algebraMap R (ZMod r₀) (aug a) = 0)
    (h : Hyp π ρ qbar f s z degree)
    (hτ : ∀ i, v i = weights i • τ (points i))
    (hk : Direct ((Algebra.ofId R (ZMod p)).comp aug) τ ρ)
    (hA : Direct ((Algebra.ofId R (ZMod r₀)).comp aug) τ (inflate π u hu))
    (red : ZMod r₀ →ₐ[R] ZMod p) [IsLocalHom red.toRingHom]
    (hred : ∀ g, (inflate π u hu g).val.map red = (ρ g).val)
    (a : Rˣ) (hpoint : ∀ x, π (X₀.frob x) = sr 0 ∧ v (φ x) = a.val • τ (X₀.frob x))
    (hf : π f = r 2) (hwild : ∃ g : G, ProTwo g ∧ f*z*f⁻¹ = g*z^(q^2))
    (hq : (u^2).val = (q : ZMod r₀))
    (h₁ : IsUnit ((q : ZMod r₀)-1)) (h₄ : IsUnit ((q : ZMod r₀)^4-1))
    (hsmall : ∀ b : ℕ, 0 < b → b ≤ Fintype.card J → IsUnit (b : ZMod r₀))
    (hd : d = 2*m) (hm : IsUnit (m : ZMod r₀))
    (hK : Fintype.card K = q^d) (hr : r₀ ∣ q^d-1)
    (L : Kˣ → ZMod r₀) (hL : ∀ x y, L (x*y) = L x + L y) (onto : Function.Surjective L)
    (ht : ∀ x : {x : E // x ≠ 0}, L (test x) = t x.val) :
    Component sys φ t := by
  have h₂ : IsUnit (2 : ZMod r₀) := isUnit_of_map_unit red.toRingHom _ (by
    rw [map_ofNat]; exact h.two.isUnit)
  have hdim := h.direct_dimension hpair.hv hτ hk
  apply component (ZMod p) hpair.ev hpair.hp hpair.hv hs hj hdim hcong
  intro δ hδ
  obtain ⟨D,hD,hc,htr⟩ := hA δ
  have hn := h.direct_generator_inertia hpair.hv hτ hdim hs hj hcong red hred δ hδ hD hc htr
  have hz : IsUnit (upper (inflate π u hu) D z) := isUnit_of_map_unit red.toRingHom _ hn.isUnit
  obtain ⟨b,hb,he⟩ := X₀.readout split hD hc hf hwild (fun x => (hpoint x).1)
    hq h₁ h₄ h₂ hsmall hd hm hK hr hz L hL onto
  have heval : normalized δ.val a v ∘ φ = dtrace D ∘ X₀.frob := by
    funext x
    rw [Function.comp_apply, normalized, (hpoint x).2, map_smul, smul_smul,
      Units.inv_mul, one_smul, Function.comp_apply, htr]
  apply unscale φ _ v δ.val a hb
  intro x hx
  rw [heval, he ⟨x,hx⟩, ht]

end Component
end BinaryHecke.Bridge

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

section Retained

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {T S : Type*} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [CommRing S]
  {π : G →* DihedralGroup N} {χ : PadicCharacter p e N s}
  {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {τ : G → T}
  [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
  {K E : Type*} [Field K] [CharP K 2] [Fintype K] [AddCommGroup E]
  {D : Elliptic.Data q N E K}
  {I F X Y V : Type*} [Fintype F] [AddCommGroup V] [Module ℤ_[p] V] [Module T V]
  [IsScalarTower ℤ_[p] T V] [Module (ZMod (p^e)) V] [SMulCommClass T (ZMod (p^e)) V]
  [IsScalarTower ℤ_[p] (ZMod (p^e)) V]
  {w : V →ₗ[ZMod (p^e)] ZMod (p^e)} {v : I → T}
  {sys : Sparse.System (ZMod (p^e)) F X Y I}
  {J Ω : Type*} [Fintype J] [CommGroup Ω] [MulDistribMulAction G Ω]
  {z f : G} {degree : G → ZMod p}

/-- Prime-power matrix component using the split-origin count and
the three-point functions. All nonzero rational points
use one scalar, with the original unnormalized Hecke operators. -/
theorem padic_explicit_component
    (P : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hK : Fintype.card K = q^N) (W : Projection K (q^N-1) (remaining n q C))
    (φ : D.twist → I)
    (hpair : sys.Perfect w ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug) v)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug),
      algebraMap ℤ_[p] (ZMod (p^e)) (aug t) = 0)
    (ι : T →+* S) (hi : Function.Injective ι) (σ : G →* (M S)ˣ)
    (hcont : Continuous τ) (ht : ∀ g, ι (τ g) = (σ g).val.trace)
    (hold : ∀ g, aug (τ g) = (χ.integral π g).val.trace)
    (hdet : ∀ g, ∃ x : ℤ_[p], (σ g).val.det = ι (algebraMap ℤ_[p] T x))
    (points : I → G) (weights : I → ℤ_[p]) (hτ : ∀ i, v i = weights i • τ (points i))
    (R : ExplicitEvidence π z (χ.scalar (ZMod (p^e))) q (horizontalUnit D) Ω)
    (split : SplitOrigin π z ((R.frob 0)^2) degree J) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hturn : π R.deck = r 1) (hdeck : (σ R.deck).val.det = 1)
    (u : ℤ_[p]ˣ) (hpoint : ∀ x, π (R.frob x) = sr 0 ∧ v (φ x) = u.val • τ (R.frob x)) :
    Component sys φ (ZMod.castHom hd (ZMod (p^e)) ∘ target D W) := by
  let f₀ := R.frob 0
  have hx : π f₀ = sr 0 := (hpoint 0).1
  have h := χ.split_hyp P he hd split hj hπ hf hx hwild
  have hbase := direct_over P he hd ι hi σ hcont ht hold R.deck f₀ hturn hx hdeck hdet
  have hk := hbase (ZMod p) (LocalParameters.residue_open p T)
  have hA := hbase (ZMod (p^e)) (LocalParameters.power_open p e T)
  let red := LocalParameters.red p he
  let out := ZMod.castHom hd (ZMod (p^e))
  have hq := P.q_power_unit_at out (by decide : 0 < 4) (by have := P.c_min; omega)
  have hn : IsUnit (n : ZMod (p^e)) := P.small_unit_at out
    (by have := P.hn; omega) (by have := P.N_bound; have := P.N_eq; omega)
  have h₁ := P.q_power_unit_at out (by decide : 0 < 1) (by have := P.c_min; omega)
  rw [pow_one] at h₁
  have hsq : ((χ.scalar (ZMod (p^e)))^2).val = (q : ZMod (p^e)) := by
    rw [Units.val_pow_eq_pow_val, χ.power_square P]
  exact direct_explicit_component (hu := χ.scalar_period _) R split hpair
    (LocalParameters.residue_surjective p) (LocalParameters.residue_jacobson p)
    hcong h hτ hk hA red (χ.reduce_val π he) u hpoint hf hwild hsq h₁ hq
    (fun t ht ht' => P.small_unit_at out ht (ht'.trans (hj.trans P.quadratic_card_bound)))
    P.N_eq hn hK (hd.trans P.full_order_dvd) (localLog W out) (localLog_mul W out)
    (localLog_onto W out (by rw [hK]) P.full_order_dvd (ZMod.castHom_surjective _))
    (fun _ => rfl)

end Retained
end BinaryHecke.Bridge
