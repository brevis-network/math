import BinaryHecke.BundleRows
import BinaryHecke.CuspCharts
import BinaryHecke.AllOperators

/-!
# Perfect support systems at a retained prime power

The input is an integral geometric model with the old dihedral trace
identity, acting on the cusp lattice of the normalized bundle classes.
The bounded operator pairing, the normalization, the sign and all test
rows are derived from this model. The output is a certificate for the
sparse system reduced modulo the chosen prime power.
-/

noncomputable section

namespace BinaryHecke

open Module Support Neighbors Parameters Dihedral DihedralGroup Spherical
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime]
  {F X I T S : Type*} [DecidableEq F] [Fintype F] [DecidableEq I] [Fintype I]
  [CommRing T] [Algebra ℤ_[p] T]
  [AddCommGroup S] [Module ℤ_[p] S] [Module T S] [Module (ZMod (p^e)) S]
  [IsScalarTower ℤ_[p] T S] [IsScalarTower ℤ_[p] (ZMod (p^e)) S]
  [SMulCommClass T (ZMod (p^e)) S]

namespace BundleRows

variable (D : BundleRows F X I) {Θ : Type*}
  {K : (D.Ω → ℤ_[p]) →ₗ[ℤ_[p]] Θ → ℤ_[p]}

/-- Integral functions on the normalized representatives with the
constant-term and sign conditions. -/
abbrev lattice (K : (D.Ω → ℤ_[p]) →ₗ[ℤ_[p]] Θ → ℤ_[p]) := cusp K (D.atkin ℤ_[p])

omit [DecidableEq F] [Fintype F] [DecidableEq I] [Fintype I] in
theorem bounded (hsingle : ∀ x, 1 < D.height.r x → ∃ z, ∀ f, K f z = f x)
    (f : D.lattice K) (x : D.Ω) (hx : x ∉ Set.range D.ι) : f.val x = 0 := by
  have hr : 1 < D.height.r x := lt_of_not_ge (mt (D.cols x).mp hx)
  obtain ⟨z,hz⟩ := hsingle x hr
  rw [← hz f.val, (mem_cusp.mp f.property).1]
  rfl

variable [Module T (D.lattice K)] [IsScalarTower ℤ_[p] T (D.lattice K)]
  [FaithfulSMul T (D.lattice K)] {v : I → T}

omit [DecidableEq F] in
theorem charts_pair
    (H : Charts K (D.atkin ℤ_[p]) v D.d q (D.ι D.split) (D.ι D.nonsplit))
    (h₂ : IsUnit (2:ℤ_[p]))
    (hsingle : ∀ x, 1 < D.height.r x → ∃ z, ∀ f, K f z = f x) :
    Duality.IntegralData (H.first h₂)
      (Divisor.hecke (d:=D.d) (N:=11) (q:ℤ_[p]) (fun i => (-1:ℤ_[p])^D.d i) v) v := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine H.integral D.ι (D.bounded hsingle) D.positive h₂ p hp
    (smul_right_injective _ hp) ?_
  intro z
  change IsLocalRing.residue ℤ_[p] z = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

variable [NeZero N] {G : Type*} [Group G]

omit [NeZero N] in
theorem two_unit (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    IsUnit (2:ℤ_[p]) := by
  have hq : 2 ≤ q^C := (by have := h.q_large; omega : 2 ≤ q).trans h.q_le
  simpa only [Nat.cast_ofNat] using h.padic_unit (by decide : 0 < 2) hq
    ((dvd_pow_self p he.ne').trans hd)

/-- Construct the certificate over the local coefficient ring. The
only old-system trace comparison is the spherical equality at the
listed places, over the integral ring. -/
def padic_perfect (h : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C)
    (H : Charts K (D.atkin ℤ_[p]) v D.d q (D.ι D.split) (D.ι D.nonsplit))
    (hsingle : ∀ x, 1 < D.height.r x → ∃ z, ∀ f, K f z = f x)
    (hop : ∀ i (f : D.lattice K), (v i • f).val = D.hecke ℤ_[p] i f.val)
    (hk : ∀ f, K (D.hecke ℤ_[p] D.second f) = K (D.hecke ℤ_[p] D.third f))
    {red : D.lattice K →ₗ[ℤ_[p]] S} (hp : IsBaseChange (ZMod (p^e)) red)
    (hact : ∀ t : T, ∀ f, t • red f = red (t • f))
    (aug : T →ₐ[ℤ_[p]] ℤ_[p]) (χ : PadicCharacter p e N s)
    (π : G →* DihedralGroup N) (points : I → G)
    (hold : ∀ i, aug (v i) =
      ((s:ℤ_[p])^4)^(D.d i) * (χ.integral π (points i)).val.trace)
    (hshape : ∀ i, if D.d i % 2 = 0 then
        π (points i) = r (D.shift i : ZMod N) ∨ π (points i) = r (-(D.shift i : ZMod N))
      else ∃ z, π (points i) = sr z) :
    (D.system s q N (p^e)).Perfect (hp.toDual (H.first (two_unit h he hd)))
      ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug) v := by
  have h₂ := two_unit h he hd
  let φ := ZMod.castHom hd (ZMod (p^e))
  let eig := fun i => oldVal s N (D.d i) (D.shift i) (ZMod (remaining n q C))
  have heig (i) : φ (eig i) = algebraMap ℤ_[p] (ZMod (p^e)) (aug (v i)) := by
    unfold eig
    rw [map_oldVal]
    exact Spherical.specialize χ aug v points D.d D.shift hold hshape i
  have hu : IsUnit (φ (eig D.second) - φ (eig D.third)) := by
    unfold eig
    rw [map_oldVal, map_oldVal, D.deg₂, D.deg₃, D.move₂, D.move₃]
    exact unit_difference χ h hd
  have hp₀ : (p:ℤ_[p])^e ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hu₂ : IsUnit (2:ZMod (p^e)) := by
    simpa only [map_ofNat] using h₂.map (algebraMap ℤ_[p] (ZMod (p^e)))
  let P := Neighbors.perfect D.ι (column D.ι D.columns) D.signEdges D.opEdges D.test
    (column_correct D.ι D.columns D.all) D.height D.d D.small
    (fun c => (D.cols _).mpr ⟨c,rfl⟩) D.sign_neighbor D.op_neighbor D.cover
    φ D.split D.nonsplit q (q:ZMod (remaining n q C))⁻¹ eig
    (ZMod.inv_mul_of_unit _ h.q_unit) hp hact (LocalParameters.power_surjective p e)
    ((p:ℤ_[p])^e) hp₀ (smul_right_injective _ hp₀) LocalParameters.power_zero_iff aug
    (D.charts_pair H h₂ hsingle) (D.bounded hsingle) (H.first_eq h₂) D.sign_sum hop
    heig hu₂ D.second D.third hu (D.atkin_involutive _) (D.hecke_commute D.second)
    (D.hecke_commute D.third) hk
  exact P.ofEq (D.system_map φ h.q_unit).symm

end BundleRows

namespace Sparse.System

universe u

/-- A geometric model witnessing the local sparse system. The input
does not assume an integral perfect pairing, a spanning theorem for
Hecke operators, or an assertion about solutions of the two matrices. -/
structure PadicInput (U : System (ZMod (p^e)) F X X I) (w : S →ₗ[ZMod (p^e)] ZMod (p^e))
    (aug : T →ₐ[ℤ_[p]] ℤ_[p]) (v : I → T) where
  n : ℕ
  a : ℕ
  s : ℕ
  q : ℕ
  N : ℕ
  C : ℕ
  [period : NeZero N]
  good : Good n a s q N C
  positive : 0 < e
  divides : p^e ∣ remaining n q C
  table : BundleRows.{u} F X I
  matrix : U = table.system s q N (p^e)
  Θ : Type u
  K : (table.Ω → ℤ_[p]) →ₗ[ℤ_[p]] Θ → ℤ_[p]
  [action : Module T (table.lattice K)]
  [tower : IsScalarTower ℤ_[p] T (table.lattice K)]
  [faithful : FaithfulSMul T (table.lattice K)]
  charts : Charts.{u} K (table.atkin ℤ_[p]) v table.d q
    (table.ι table.split) (table.ι table.nonsplit)
  singleton : ∀ x, 1 < table.height.r x → ∃ z, ∀ f, K f z = f x
  modification : ∀ i (f : table.lattice K), (v i • f).val = table.hecke ℤ_[p] i f.val
  constant : ∀ f, K (table.hecke ℤ_[p] table.second f) = K (table.hecke ℤ_[p] table.third f)
  red : table.lattice K →ₗ[ℤ_[p]] S
  base : IsBaseChange (ZMod (p^e)) red
  compatible : ∀ t : T, ∀ f, t • red f = red (t • f)
  coeff : ∀ f, w (red f) = algebraMap ℤ_[p] (ZMod (p^e))
    (charts.first (BundleRows.two_unit good positive divides) f)
  G : Type u
  [group : Group G]
  character : PadicCharacter p e N s
  deck : G →* DihedralGroup N
  points : I → G
  old : ∀ i, aug (v i) =
    ((s:ℤ_[p])^4)^(table.d i) * (character.integral deck (points i)).val.trace
  shape : ∀ i, if table.d i % 2 = 0 then
      deck (points i) = r (table.shift i : ZMod N) ∨
      deck (points i) = r (-(table.shift i : ZMod N))
    else ∃ z, deck (points i) = sr z

attribute [instance] PadicInput.period PadicInput.action PadicInput.tower PadicInput.faithful
  PadicInput.group

namespace PadicInput

variable {U : System (ZMod (p^e)) F X X I} {w : S →ₗ[ZMod (p^e)] ZMod (p^e)}
  {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {v : I → T} (H : U.PadicInput w aug v)

/-- Direct input to the local Hecke and Galois assembly. -/
def perfect : U.Perfect w ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug) v := by
  let P := H.table.padic_perfect H.good H.positive H.divides H.charts H.singleton
    H.modification H.constant H.base H.compatible aug H.character H.deck H.points H.old H.shape
  have hw : w = H.base.toDual
      (H.charts.first (BundleRows.two_unit H.good H.positive H.divides)) := by
    apply H.base.algHom_ext
    intro f
    rw [H.coeff, H.base.toDual_comp_apply]
  rw [hw]
  exact P.ofEq H.matrix

omit [IsScalarTower ℤ_[p] T S] [SMulCommClass T (ZMod (p^e)) S]

/-- All the integral data before mod-`p^e` reduction, including explicit
operators indexed by effective divisors of degree at most eleven. -/
theorem integral : Duality.IntegralData
    (H.charts.first (BundleRows.two_unit H.good H.positive H.divides))
    (Divisor.hecke (d:=H.table.d) (N:=11) (H.q:ℤ_[p])
      (fun i => (-1:ℤ_[p])^H.table.d i) v) v :=
  H.table.charts_pair H.charts (BundleRows.two_unit H.good H.positive H.divides) H.singleton

include H in
theorem finite : Module.Finite ℤ_[p] T := H.integral.finite

include H in
theorem free : Module.Free ℤ_[p] T := H.integral.free

include H in
theorem adjoin : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤ := H.integral.adjoin

/-- Integral multiplicity one for the old vector, directly on the
underlying lattice and without a generic-fiber assumption. -/
theorem oldLine {h : H.table.lattice H.K}
    (he : ∀ i, v i • h = aug (v i) • h) (hn : h ≠ 0) :
    Old.Eigen aug (Algebra.lsmul ℤ_[p] ℤ_[p] (H.table.lattice H.K)) h ∧
      Old.Line aug (Algebra.lsmul ℤ_[p] ℤ_[p] (H.table.lattice H.K)) h :=
  H.integral.oldLine aug he hn

end PadicInput
end Sparse.System
end BinaryHecke
