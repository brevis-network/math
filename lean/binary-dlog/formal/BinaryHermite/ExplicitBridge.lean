import BinaryHermite.ScalarPadic
import BinaryHecke.ExplicitBridge

/-!
# Explicit degree-two functions for square binary constant fields

This specialization uses `Scalars`, with q = 2^(2a) and d = 2n. The
only condition on the lifted d-th root of unity is agreement with
2^a at the full retained precision.
-/

noncomputable section

namespace BinaryHermite.Scalars

open BinaryKummer BinaryHecke BinaryHecke.Bridge BinaryHecke.Parameters
  BinaryHecke.Cocycle BinaryHecke.GaloisBound BinaryHecke.Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

variable {p e n a q d C : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}

def reduceUnit (u : ℤ_[p]ˣ) (A : Type*) [CommRing A] [Algebra ℤ_[p] A] : Aˣ :=
  Units.map (algebraMap ℤ_[p] A).toMonoidHom u

theorem reduce_period (hu : u^d = 1) (A : Type*) [CommRing A] [Algebra ℤ_[p] A] :
    (reduceUnit u A)^d = 1 := by
  rw [reduceUnit, ← map_pow, hu, map_one]

theorem separated_root (P : Scalars n a q d C)
    (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hu₀ : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    IsUnit (u.val - (u⁻¹).val) := by
  apply separated
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_pow, map_one, P.root_square_at (root_residue he hu₀)]
  let out := ZMod.castHom ((dvd_pow_self p he.ne').trans hd) (ZMod p)
  simpa only [pow_one] using P.q_power_unit_at out (by decide : 0 < 1)
    (by have := P.c_min; omega)

variable [NeZero d] {G : Type*} [Group G] [TopologicalSpace G]
  {π : G →* DihedralGroup d} {z o f s₀ : G} {degree : G → ZMod p}
  {J : Type*} [Fintype J]

theorem split_hypothesis (P : Scalars n a q d C)
    (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hu : u^d = 1) (hu₀ : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a)
    (H : SplitOrigin π z o degree J) (hj : Fintype.card J ≤ q^C)
    (hπ : Function.Surjective π) (hf : π f = r 2) (hs : π s₀ = sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp π (inflate π (reduceUnit u (ZMod p)) (reduce_period hu _))
      ((reduceUnit u (ZMod p))^2) f s₀ z degree := by
  have hp := (dvd_pow_self p he.ne').trans hd
  let out := ZMod.castHom hp (ZMod p)
  have hsmall := lt_of_le_of_lt hj (P.retained_large Fact.out hp)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_two] using (P.small_unit_at out (show 0 < 2 by decide)
      (by have := P.q_large; have := P.q_le; omega)).ne_zero
  have hN := (P.small_unit_at out (Nat.mul_pos (show 0 < 2 by decide) P.N_pos)
    P.double_N_bound).ne_zero
  have h4 : (q : ZMod p)^4 ≠ 1 :=
    sub_ne_zero.mp (P.q_power_unit_at out (show 0 < 4 by decide) (by have := P.c_min; omega)).ne_zero
  have hv : ((reduceUnit u (ZMod p))^2).val = (q : ZMod p) := by
    rw [Units.val_pow_eq_pow_val]
    exact P.root_square_at (root_residue he hu₀)
  exact H.hyp hsmall h2 hπ (by rw [DihedralGroup.card]; exact hN)
    (fun _ => Dihedral.trivial (reduce_period hu _))
    (Dihedral.frob (reduce_period hu _) hf) (Dihedral.transposition (reduce_period hu _) hs)
    (by rw [hv]; exact h4) hv hwild

variable [ContinuousMul G]
  {T S : Type*} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [CommRing S] {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {τ : G → T}

/-- The same continuous integral trace suffices at all finite
precisions, including the one extra digit for the upper bound. -/
theorem direct_over_scalar
    (P : Scalars n a q d C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hu : u^d = 1) (hu₀ : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a)
    (ι : T →+* S) (hi : Function.Injective ι) (σ : G →* (M S)ˣ)
    (hcont : Continuous τ) (ht : ∀ g, ι (τ g) = (σ g).val.trace)
    (hold : ∀ g, aug (τ g) = (inflate π u hu g).val.trace)
    (g h : G) (hg : π g = r 1) (hh : π h = sr 0) (hd₀ : (σ g).val.det = 1)
    (hdet : ∀ g, ∃ x : ℤ_[p], (σ g).val.det = ι (algebraMap ℤ_[p] T x))
    (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    (hopen : IsOpen ((RingHom.ker (algebraMap ℤ_[p] A) • (⊤ : Submodule ℤ_[p] T) :
      Submodule ℤ_[p] T) : Set T)) :
    Direct ((Algebra.ofId ℤ_[p] A).comp aug) τ
      (inflate π (reduceUnit u A) (reduce_period hu A)) := by
  have hmap (x : G) : ((Algebra.ofId ℤ_[p] A).comp aug) (τ x) =
      (inflate π (reduceUnit u A) (reduce_period hu A) x).val.trace := by
    change algebraMap ℤ_[p] A (aug (τ x)) = _
    rw [hold, ← Dihedral.specialize hu π (algebraMap ℤ_[p] A) (reduce_period hu A) rfl x,
      Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    rfl
  have hsep := (P.separated_root he hd hu₀).map (algebraMap ℤ_[p] A)
  rw [map_sub] at hsep
  exact Direct.of_generic ι hi _ σ _ _ hcont ht hmap g h _ hd₀
    (Dihedral.translation (reduce_period hu A) hg)
    (Dihedral.transposition (reduce_period hu A) hh) hsep hdet hopen

variable [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
  {K E : Type*} [Field K] [CharP K 2] [Fintype K] [AddCommGroup E]
  {D : Elliptic.Data q d E K}
  {I F X Y V : Type*} [Fintype F] [AddCommGroup V] [Module ℤ_[p] V] [Module T V]
  [IsScalarTower ℤ_[p] T V] [Module (ZMod (p^e)) V] [SMulCommClass T (ZMod (p^e)) V]
  [IsScalarTower ℤ_[p] (ZMod (p^e)) V]
  {w : V →ₗ[ZMod (p^e)] ZMod (p^e)} {v : I → T}
  {sys : Sparse.System (ZMod (p^e)) F X Y I}
  {Ω : Type*} [CommGroup Ω] [MulDistribMulAction G Ω]

/-- A complete prime-power component under the general square-field
parameters. Only the upper bound q^C is used for the size of J. -/
theorem padic_explicit_component
    (P : Scalars n a q d C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hu : u^d = 1) (hu₀ : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a)
    (hK : Fintype.card K = q^d) (W : Projection K (q^d-1) (remaining n q C))
    (φ : D.twist → I)
    (hpair : sys.Perfect w ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug) v)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug),
      algebraMap ℤ_[p] (ZMod (p^e)) (aug t) = 0)
    (ι : T →+* S) (hi : Function.Injective ι) (σ : G →* (M S)ˣ)
    (hcont : Continuous τ) (ht : ∀ g, ι (τ g) = (σ g).val.trace)
    (hold : ∀ g, aug (τ g) = (inflate π u hu g).val.trace)
    (hdet : ∀ g, ∃ x : ℤ_[p], (σ g).val.det = ι (algebraMap ℤ_[p] T x))
    (points : I → G) (weights : I → ℤ_[p]) (hτ : ∀ i, v i = weights i • τ (points i))
    (R : ExplicitEvidence π z (reduceUnit u (ZMod (p^e))) q (horizontalUnit D) Ω)
    (split : SplitOrigin π z ((R.frob 0)^2) degree J) (hj : Fintype.card J ≤ q^C)
    (hπ : Function.Surjective π) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hturn : π R.deck = r 1) (hdeck : (σ R.deck).val.det = 1)
    (q₀ : ℤ_[p]ˣ) (hpoint : ∀ x, π (R.frob x) = sr 0 ∧ v (φ x) = q₀.val • τ (R.frob x)) :
    Component sys φ (ZMod.castHom hd (ZMod (p^e)) ∘ target D W) := by
  have hx := (hpoint 0).1
  have h := P.split_hypothesis he hd hu hu₀ split hj hπ hf hx hwild
  have hbase := P.direct_over_scalar he hd hu hu₀ ι hi σ hcont ht hold R.deck (R.frob 0)
    hturn hx hdeck hdet
  have hk := hbase (ZMod p) (LocalParameters.residue_open p T)
  have hA := hbase (ZMod (p^e)) (LocalParameters.power_open p e T)
  let red := LocalParameters.red p he
  let out := ZMod.castHom hd (ZMod (p^e))
  have hred (g : G) :
      (inflate π (reduceUnit u (ZMod (p^e))) (reduce_period hu _) g).val.map red =
      (inflate π (reduceUnit u (ZMod p)) (reduce_period hu _) g).val :=
    Dihedral.specialize (reduce_period hu _) π red.toRingHom (reduce_period hu _)
      (red.commutes _) g
  have hq := P.q_power_unit_at out (by decide : 0 < 4) (by have := P.c_min; omega)
  have hn : IsUnit (n : ZMod (p^e)) := P.small_unit_at out
    (by have := P.hn; omega) (by have := P.N_bound; have := P.N_eq; omega)
  have h₁ := P.q_power_unit_at out (by decide : 0 < 1) (by have := P.c_min; omega)
  rw [pow_one] at h₁
  have hsq : ((reduceUnit u (ZMod (p^e)))^2).val = (q : ZMod (p^e)) := by
    rw [Units.val_pow_eq_pow_val]
    exact P.root_square_at hu₀
  exact direct_explicit_component (hu := reduce_period hu _) R split hpair
    (LocalParameters.residue_surjective p) (LocalParameters.residue_jacobson p)
    hcong h hτ hk hA red hred q₀ hpoint hf hwild hsq h₁ hq
    (fun t ht ht' => P.small_unit_at out ht (ht'.trans hj))
    P.N_eq hn hK (hd.trans P.full_order_dvd) (localLog W out) (localLog_mul W out)
    (localLog_onto W out (by rw [hK]) P.full_order_dvd (ZMod.castHom_surjective _))
    (fun _ => rfl)

end BinaryHermite.Scalars
