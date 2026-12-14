import BinaryHecke.BridgeCurve
import BinaryHecke.BridgeDirect
import BinaryHecke.ExactScalar
import BinaryHecke.GaloisParameters
import BinaryHecke.Perfect
import BinaryHecke.WeakRec

/-!
# Prime-power readout from the integral trace and Artin reciprocity

The trace may be interpolated solely in characteristic zero. A first
variation is constructed over each residue ring directly. The old
character over each such ring comes from the inflated dihedral action.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {T S : Type*} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [CommRing S]
  {π : G →* DihedralGroup N} {χ : PadicCharacter p e N s}
  {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {τ : G → T}

/-- The two coefficient rings use the same trace in the integral
operator algebra. No integral matrix lift is an input. -/
theorem direct_over (P : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (ι : T →+* S) (hi : Function.Injective ι) (σ : G →* (M S)ˣ)
    (hcont : Continuous τ) (ht : ∀ g, ι (τ g) = (σ g).val.trace)
    (hold : ∀ g, aug (τ g) = (χ.integral π g).val.trace)
    (h t : G) (hh : π h = r 1) (hx : π t = sr 0) (hdet₀ : (σ h).val.det = 1)
    (hdet : ∀ g, ∃ x : ℤ_[p], (σ g).val.det = ι (algebraMap ℤ_[p] T x))
    (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    (hopen : IsOpen ((RingHom.ker (algebraMap ℤ_[p] A) • (⊤ : Submodule ℤ_[p] T) :
      Submodule ℤ_[p] T) : Set T)) :
    Direct ((Algebra.ofId ℤ_[p] A).comp aug) τ (χ.over π A) := by
  have ht₀ (g : G) : ((Algebra.ofId ℤ_[p] A).comp aug) (τ g) = (χ.over π A g).val.trace := by
    change algebraMap ℤ_[p] A (aug (τ g)) = _
    rw [hold,← χ.over_val π A g,Matrix.trace_fin_two,Matrix.trace_fin_two,map_add]
    rfl
  exact Direct.of_generic ι hi _ σ _ _ hcont ht ht₀ h t _ hdet₀ (χ.diagonal_at hh A)
    (χ.exchange_at hx A) (χ.separated_at P he hd A) hdet hopen

variable [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
  {K E : Type*} [Field K] [CharP K 2] [Fintype K] [AddCommGroup E]
  {D : Elliptic.Data q N E K} {c₀ c₁ : K} {model : Anti.Ordinary D c₀ c₁}
  {I F X Y V : Type*} [Fintype F] [AddCommGroup V] [Module ℤ_[p] V] [Module T V]
  [IsScalarTower ℤ_[p] T V] [Module (ZMod (p^e)) V] [SMulCommClass T (ZMod (p^e)) V]
  [IsScalarTower ℤ_[p] (ZMod (p^e)) V]
  {w : V →ₗ[ZMod (p^e)] ZMod (p^e)} {v : I → T}
  {sys : Sparse.System (ZMod (p^e)) F X Y I}
  {Fun Div J : Type*} [CommGroup Fun] [AddCommGroup Div] [AddCommGroup J] [Fintype J]
  {res : Fun →* Residues.Four Kˣ} {pull : Fun → Fun} {div : Fun → Div}
  {pt : D.twist → Div} {z f : G} {degree : G → ZMod p} {rep : ℤ × J → G}

/-- One prime-power component. The two classical reciprocity inputs
are given on group elements. The only geometric test divisors required
are the horizontal lines at nonzero twist-rational points. -/
theorem padic_component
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
    (art : Artin π z degree rep) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (U : Weak.Evaluation model res pull) (hdiv : Horizontal U div pt)
    (R : Weak.Reciprocity π z res pull div pt)
    (hturn : π R.deck = r 1) (hdeck : (σ R.deck).val.det = 1)
    (u : ℤ_[p]ˣ) (hpoint : ∀ x, π (R.frob x) = sr 0 ∧ v (φ x) = u.val • τ (R.frob x)) :
    Component sys φ (ZMod.castHom hd (ZMod (p^e)) ∘ target D W) := by
  let f₀ := R.frob 0
  have hx : π f₀ = sr 0 := (hpoint 0).1
  have h := χ.residual_hyp P he hd art hj hπ hf hx hwild
  have hbase := direct_over P he hd ι hi σ hcont ht hold R.deck f₀ hturn hx hdeck hdet
  have hk := hbase (ZMod p) (LocalParameters.residue_open p T)
  have hA := hbase (ZMod (p^e)) (LocalParameters.power_open p e T)
  let red := LocalParameters.red p he
  let out := ZMod.castHom hd (ZMod (p^e))
  have h₂ : IsUnit (2 : ZMod (p^e)) := (isUnit_map_iff red.toRingHom _).mp (by
    rw [map_ofNat]; exact isUnit_iff_ne_zero.mpr h.two)
  refine of_direct (pull := pull) hpair.ev hpair.hp hpair.hv (LocalParameters.residue_surjective p)
    (LocalParameters.residue_jacobson p) hcong h hτ hk hA red (χ.reduce_val π he)
    u div pt R.frob (P.local_q_order he hd) (horizontal U W out P.q_power hdiv)
    (fun x => ⟨χ.exchange_at (hpoint x).1 _,(hpoint x).2⟩) ?_
  intro A hD hc
  exact U.hrec_direct P.q_power P.N_even hK R art.inertia
    (fun _ h₀ => Dihedral.trivial (χ.scalar_period _) h₀) hD hc h₂
    (P.local_q_val hd).symm (χ.scalar _) (χ.power_square P)
    (χ.diagonal_at hturn _) _ (localLog_mul W out)
    (localLog_onto W out (by rw [hK]) P.full_order_dvd (ZMod.castHom_surjective _))

end BinaryHecke.Bridge
