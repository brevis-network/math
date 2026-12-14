import BinaryHecke.InertiaBound
import BinaryHecke.SplitOrigin

/-!
# The integral cotangent module at a retained prime

The final theorem uses the actual p-adic integers and the same dihedral
character at all precisions. The assumptions on the operator algebra are
an integral factor projection, the continuous interpolation identities,
generation by the indicated operators and the congruence lower bound.
The group-theoretic input is the geometric dihedral quotient with the
Frobenius and inertia relations. For unramified characters one can
use either the Artin map or the point count for split covers.
-/

noncomputable section

namespace BinaryHecke.InertiaBound

open Parameters LocalParameters Dihedral GaloisBound Cocycle
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G B : Type*} [Group G] [TopologicalSpace G] [CommRing B] [Algebra ℤ_[p] B]
  {π : G →* DihedralGroup N} {f z : G} {σ : G →* (M B)ˣ}
  {aug : B →ₐ[ℤ_[p]] ℤ_[p]}

omit [TopologicalSpace G] in
theorem padic_specialize (χ : PadicCharacter p e N s)
    (hs : ∀ g, (σ g).val.map aug = (χ.integral π g).val)
    (A : Type*) [CommRing A] [Algebra ℤ_[p] A] (g : G) :
    (σ g).val.map ((Algebra.ofId ℤ_[p] A).comp aug) = (χ.over π A g).val := by
  rw [← χ.over_val, ← hs]
  rfl

variable [TopologicalSpace B] [T2Space B] [IsTopologicalAddGroup B] [ContinuousSMul ℤ_[p] B]

/-- The finite-precision input is automatic for the next quotient.
The geometric assumptions are stated before any reduction. -/
theorem padic_next [Module.Finite ℤ_[p] B]
    (h : Good n a s q N C) (χ : PadicCharacter p e N s)
    (hnext : ¬p^(e+1) ∣ q^N - 1)
    (hf : π f = DihedralGroup.r 2) (hz : π z = 1)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hc : ∀ i j, Continuous (fun g => (σ g).val i j))
    (hs : ∀ g, (σ g).val.map aug = (χ.integral π g).val) :
    Next aug σ (χ.over π (ZMod (p^(e+1)))) f z ((χ.scalar (ZMod (p^(e+1))))^2) q n := by
  refine Next.of_continuous (power_open p (e+1) B) hc (padic_specialize χ hs _) ?_ ?_
  · refine ⟨Dihedral.trivial _ hz, Dihedral.frob _ hf, ?_, hwild⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← h.N_eq, χ.scalar_period, Units.val_one]
  · apply extra_digit h.q_pos
    rw [← h.N_eq]
    exact hnext

/-- The integral quotient by p^e is the specified ZMod with the
reduction algebra structure. -/
theorem power_equiv (p e : ℕ) [Fact p.Prime] :
    Nonempty ((ℤ_[p] ⧸ Ideal.span {(p:ℤ_[p])^e}) ≃ₗ[ℤ_[p]] ZMod (p^e)) := by
  let v := Algebra.linearMap ℤ_[p] (ZMod (p^e))
  have hk : LinearMap.ker v = Ideal.span {(p:ℤ_[p])^e} := by
    ext x
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    exact power_zero_iff x
  exact ⟨((LinearMap.ker v).quotEquivOfEq _ hk).symm.trans
    (v.quotKerEquivOfSurjective (power_surjective p e))⟩

variable {T I J : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Finite ℤ_[p] T]
  {proj : T →ₐ[ℤ_[p]] B}
  {degree : G → ZMod p} {s₀ : G}
  {v : I → T} {points : I → G} {weights : I → ℤ_[p]}

/-- Integral structure from the residual group hypotheses, with no
assumptions on the length or rank of the cotangent module. -/
theorem padic_exact_hyp
    (h : Good n a s q N C) (χ : PadicCharacter p e N s)
    (hp : p ∣ remaining n q C) (he : e = (remaining n q C).factorization p)
    (hyp : Hyp π (χ.over π (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree)
    (hf : π f = DihedralGroup.r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hproj : LocalFactor.Projects proj) (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (hc : ∀ i j, Continuous (fun g => (σ g).val i j))
    (hs : ∀ g, (σ g).val.map aug = (χ.integral π g).val)
    (hd : ∀ g, ∃ r : ℤ_[p], (σ g).val.det = algebraMap ℤ_[p] B r)
    (hv : ∀ i, proj (v i) = weights i • (σ (points i)).val.trace)
    (hl : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp proj)),
      (p:ℤ_[p])^e ∣ aug (proj t)) :
    Nonempty (Cotangent.C (aug.comp proj) ≃ₗ[ℤ_[p]] ZMod (p^e)) := by
  have : Module.Finite ℤ_[p] B :=
    Module.Finite.of_surjective proj.toLinearMap hproj.onto
  have prime : p.Prime := Fact.out
  have hnext : ¬p^(e+1) ∣ q^N - 1 := by
    rw [prime.pow_dvd_iff_le_factorization h.full_order_pos.ne', h.valuation prime hp, ← he]
    exact Nat.not_succ_le_self e
  have interp : Interpolates ((Algebra.ofId ℤ_[p] (ZMod p)).comp aug)
      (proj ∘ v) points weights σ (χ.over π (ZMod p)) :=
    Interpolates.of_continuous (residue_open p B) hc (padic_specialize χ hs _) hd hv
  have Nxt := padic_next h χ hnext hf hyp.inertia hwild hc hs
  have hunit (x : ℤ_[p]) (hx : ¬(p:ℤ_[p]) ∣ x) : IsUnit x :=
    isUnit_of_map_unit (algebraMap ℤ_[p] (ZMod p)) x
      (show algebraMap ℤ_[p] (ZMod p) x ≠ 0 from mt (residue_zero_iff x).mp hx).isUnit
  have hzero : algebraMap ℤ_[p] (ZMod (p^(e+1))) ((p:ℤ_[p])^(e+1)) = 0 :=
    (power_zero_iff _).mpr (dvd_refl _)
  obtain ⟨E⟩ := Nxt.exact_cotangent hyp hproj hgen interp (red p (Nat.succ_pos e))
    (residue_surjective p) (residue_jacobson p) hunit hzero hl
  obtain ⟨F⟩ := power_equiv p e
  exact ⟨E.trans F⟩

/-- Exact cotangent module using the unramified Artin map. -/
theorem padic_exact [AddCommGroup J] [Fintype J] {rep : ℤ × J → G}
    (h : Good n a s q N C) (χ : PadicCharacter p e N s)
    (hp : p ∣ remaining n q C) (he : e = (remaining n q C).factorization p)
    (H : Artin π z degree rep) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = DihedralGroup.r 2)
    (hs₀ : π s₀ = DihedralGroup.sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hproj : LocalFactor.Projects proj) (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (hc : ∀ i j, Continuous (fun g => (σ g).val i j))
    (hs : ∀ g, (σ g).val.map aug = (χ.integral π g).val)
    (hd : ∀ g, ∃ r : ℤ_[p], (σ g).val.det = algebraMap ℤ_[p] B r)
    (hv : ∀ i, proj (v i) = weights i • (σ (points i)).val.trace)
    (hl : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp proj)),
      (p:ℤ_[p])^e ∣ aug (proj t)) :
    Nonempty (Cotangent.C (aug.comp proj) ≃ₗ[ℤ_[p]] ZMod (p^e)) := by
  have prime : p.Prime := Fact.out
  have hpos : 0 < e := by rw [he]; exact prime.factorization_pos_of_dvd h.remaining_pos.ne' hp
  have hpow : p^e ∣ remaining n q C := by rw [he]; exact Nat.ordProj_dvd _ _
  exact padic_exact_hyp h χ hp he (χ.residual_hyp h hpos hpow H hj hπ hf hs₀ hwild)
    hf hwild hproj hgen hc hs hd hv hl

/-- Exact cotangent module using the point count for unramified
covers with the origin split. This version takes no Artin map. -/
theorem padic_exact_split [Fintype J] {o : G}
    (h : Good n a s q N C) (χ : PadicCharacter p e N s)
    (hp : p ∣ remaining n q C) (he : e = (remaining n q C).factorization p)
    (H : SplitOrigin π z o degree J) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = DihedralGroup.r 2)
    (hs₀ : π s₀ = DihedralGroup.sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hproj : LocalFactor.Projects proj) (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (hc : ∀ i j, Continuous (fun g => (σ g).val i j))
    (hs : ∀ g, (σ g).val.map aug = (χ.integral π g).val)
    (hd : ∀ g, ∃ r : ℤ_[p], (σ g).val.det = algebraMap ℤ_[p] B r)
    (hv : ∀ i, proj (v i) = weights i • (σ (points i)).val.trace)
    (hl : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp proj)),
      (p:ℤ_[p])^e ∣ aug (proj t)) :
    Nonempty (Cotangent.C (aug.comp proj) ≃ₗ[ℤ_[p]] ZMod (p^e)) := by
  have prime : p.Prime := Fact.out
  have hpos : 0 < e := by rw [he]; exact prime.factorization_pos_of_dvd h.remaining_pos.ne' hp
  have hpow : p^e ∣ remaining n q C := by rw [he]; exact Nat.ordProj_dvd _ _
  exact padic_exact_hyp h χ hp he (χ.split_hyp h hpos hpow H hj hπ hf hs₀ hwild)
    hf hwild hproj hgen hc hs hd hv hl

end BinaryHecke.InertiaBound
