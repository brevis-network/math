import BinaryHecke.BridgePadic
import BinaryHecke.Reciprocity
import BinaryHecke.SplitOrigin

/-!
# Prime-power readout through a Kummer radical

This connects the independent `Reciprocity` calculation to the same
matrix component as `Bridge.padic_component`. It uses the rational
point bound for a split unramified cover, and Kummer theory with the
Weil product identity for horizontal lines. The arithmetic inputs are
listed in `SplitOrigin`, `Roots`, `Specializations` and `Weil`.
-/

noncomputable section

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

section Data

variable {q N : ℕ} {E K : Type*} [AddCommGroup E] [Field K] [CharP K 2]

/-- The value of the horizontal test function at the chosen Lang point.
Nonvanishing follows from the degree of its abscissa. -/
def horizontalUnit (D : Elliptic.Data q N E K) (x : {x : D.twist // x ≠ 0}) : Kˣ :=
  Units.mk0 (D.alpha + D.x x.val.val)
    (D.alpha_shift_ne (D.fixed_anti (fun h => x.property (Subtype.ext h)) x.val.property))

variable {G B A H : Type*} [Group G] [TopologicalSpace G] [Group B] [CommRing A] [CommGroup H]

/-- The quotient πK cuts out the function field of the cover over the
large constant field. Ω is the group of nonzero elements of the chosen
Galois extension unramified outside the marked point. A Kummer root may
be chosen separately for each locally constant first variation.

The hypotheses in `realize` refer to actions on that root, its local
specializations, and equality in the multiplicative group H. No unit
inertia value, log readout, or proportionality is assumed. -/
structure KummerEvidence (πK : G →* B) (ρA : G →* (M A)ˣ) (z : G) (q m : ℕ)
    (test : {x : E // x ≠ 0} → H)
    (Ω : Type*) [CommGroup Ω] [MulDistribMulAction G Ω] where
  deck : G
  frob : E → G
  realize : ∀ D : G → M A, Deriv ρA D → IsLocallyConstant (coc ρA D) →
    ∃ T : Reciprocity.Roots πK ρA D q Ω, T.h = deck ∧ T.zp 0 = z ∧
      ∃ S : Reciprocity.Specializations T m (fun x => dtrace D (frob x)) H,
        S.frob = frob ∧ Nonempty (Reciprocity.Weil S Subtype.val test)

end Data

section Component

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
  {J B Ω : Type*} [Fintype J] [Group B] [CommGroup Ω] [MulDistribMulAction G Ω]
  {πK : G →* B} {z o f : G} {degree : G → ZMod p}

/-- Prime-power matrix component using the split-origin count and
the Kummer route to Weil reciprocity. All nonzero rational points
use one scalar, with the original unnormalized Hecke operators. -/
theorem padic_kummer_component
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
    (split : SplitOrigin π z o degree J) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (R : KummerEvidence πK (χ.over π (ZMod (p^e))) z q n (horizontalUnit D) Ω)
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
  have h₂ : IsUnit (2 : ZMod (p^e)) := (isUnit_map_iff red.toRingHom _).mp (by
    rw [map_ofNat]; exact isUnit_iff_ne_zero.mpr h.two)
  have hq := P.q_power_unit_at out (by decide : 0 < 4) (by have := P.c_min; omega)
  have hn : IsUnit (n : ZMod (p^e)) := P.small_unit_at out
    (by have := P.hn; omega) (by have := P.N_bound; have := P.N_eq; omega)
  have hdim := h.direct_dimension hpair.hv hτ hk
  have hs := LocalParameters.residue_surjective p
  have hr := LocalParameters.residue_jacobson p
  apply component (ZMod p) hpair.ev hpair.hp hpair.hv hs hr hdim hcong
  intro δ hδ
  obtain ⟨D₁,hD,hc,htr⟩ := hA δ
  obtain ⟨T₁,_,hz,S₁,_,⟨W₁⟩⟩ := R.realize D₁ hD hc
  have hi₁ := h.direct_generator_inertia hpair.hv hτ hdim hs hr hcong red
    (χ.reduce_val π he) δ hδ hD hc htr
  have hu : IsUnit (upper (χ.over π (ZMod (p^e))) D₁ (T₁.zp 0)) := by
    rw [hz]
    exact isUnit_of_map_unit red.toRingHom _ hi₁.isUnit
  obtain ⟨c,hunit,hvals⟩ := W₁.anti_table hD hq hn h₂ hu (localLog W out)
    (localLog_mul W out)
    (localLog_onto W out (by rw [hK]) P.full_order_dvd (ZMod.castHom_surjective _))
  have heval : normalized δ.val u v ∘ φ = fun x => dtrace D₁ (R.frob x) := by
    funext x
    rw [Function.comp_apply, normalized, (hpoint x).2, map_smul, smul_smul,
      Units.inv_mul, one_smul, htr]
  apply unscale φ _ v δ.val u hunit
  intro x hne
  rw [heval]
  exact hvals ⟨x,hne⟩

end Component
end BinaryHecke.Bridge
