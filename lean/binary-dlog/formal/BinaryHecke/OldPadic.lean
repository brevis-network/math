import BinaryHecke.Stabilizer
import BinaryHecke.Weighted

/-!
# The integral old-line bound at a retained prime power

The arithmetic inputs are supplied by the parameter selection and Hensel
lift. Weighted flag counts give the self-pairing, and a path of increasing
height produces a primitive coordinate on a central orbit.
-/

namespace BinaryHecke.Old

open Parameters
open scoped BinaryHecke.LocalParameters

variable {n a s q N C p e : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
  {T S V D : Type*} [CommRing T] [Algebra ℤ_[p] T] [AddCommGroup S] [Module ℤ_[p] S]
  [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup D] [Module ℤ_[p] D]
  {χ : T →ₐ[ℤ_[p]] ℤ_[p]} {ρ : T →ₐ[ℤ_[p]] Module.End ℤ_[p] S}

/-- Specialization of the pairing argument. The auxiliary eigenvalue and
the scalar in the crossed pairing are the standard spherical values. -/
theorem padic_old_line_bound (g : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4)
    (b : LinearMap.BilinForm ℤ_[p] V) (j : S →ₗ[ℤ_[p]] V)
    (hadj : ∀ (t : T) (x y : S), b (j (ρ t x)) (j y) = b (j x) (j (ρ t y)))
    (C₀ : V →ₗ[ℤ_[p]] D) (W L : Module.End ℤ_[p] V)
    (hs : ∀ v, C₀ v = 0 → W v = -v → v ∈ j.range)
    (hw : Function.Involutive W)
    (hcomm : ∀ x, W (L x) = L (W x))
    (hkill : ∀ x, C₀ (L x) = 0)
    (hwAdj : ∀ x y, b (W x) y = b x (W y))
    (hLAdj : ∀ x y, b (L x) y = b x (L y))
    {h : S} {f z : V} {r : ℤ_[p]}
    (hline : Line χ ρ h) (heig : Eigen χ ρ h)
    (hdef : j h = f - W f)
    (hdiag : b f f = ((q:ℤ_[p])^2 + 1) * r)
    (hcross : b f (W f) = eigen (q:ℤ_[p]) u 1 * r)
    (haux : L (j h) = (eigen (q:ℤ_[p]) u 2 - eigen (q:ℤ_[p]) u 3) • j h)
    (hz : IsUnit (b (j h) z)) :
    ∀ t ∈ Module.annihilator T (Cotangent.I χ),
      algebraMap ℤ_[p] (ZMod (p^e)) (χ t) = 0 := by
  let : Nontrivial (ZMod (p^e)) := ZMod.nontrivial_iff.mpr
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt he.ne').ne'
  obtain ⟨ht, hred, hcong, h₁, h₅⟩ := g.local_old he hd hu
  refine old_line_bound (b.compl₁₂ j j) b j (fun _ _ => rfl) hadj C₀ W L hs hw hcomm
    hkill hwAdj hLAdj hline heig hdef hdiag hcross ?_ hz ht hred hcong h₁ h₅
  rw [haux]
  congr 1
  unfold eigen
  ring

section Stabilizers

open MulAction

variable {B k E H : Type*} [CommRing B] [IsLocalRing B] [Field k] [Fintype k] [CharP k 2]

/-- A faithful rank-two local action suffices to define all signed
weights, even for unbounded automorphism group orders. -/
theorem padic_weights (g : Good n a s q N C) (hp : p ∣ remaining n q C)
    (hk : Fintype.card k = q) (φ : B →+* k) (hφ : Function.Surjective φ)
    (G : E → Type*) [∀ z, Group (G z)] [∀ z, Finite (G z)]
    (i : ∀ z, G z →* Matrix (Fin 2) (Fin 2) B) (hi : ∀ z, Function.Injective (i z))
    (ε : E → ℤ_[p]) (hε : ∀ z, (ε z)^2 = 1) :
    ∃! w : E → ℤ_[p], (∀ z, (Nat.card (G z):ℤ_[p]) * w z = ε z) ∧
      (∀ z, ((Nat.card (G z):ℤ_[p]) * w z)^2 = 1) := by
  have hunit (z : E) := g.padic_stabilizer_unit hp hk φ hφ (i z) (hi z)
  have hex (z : E) : ∃ w : ℤ_[p], (Nat.card (G z):ℤ_[p]) * w = ε z := by
    obtain ⟨w, ⟨_, hw⟩, _⟩ := Stabilizer.signed_weight (hunit z)
      (IsUnit.of_pow_eq_one (hε z) (by decide))
    exact ⟨w, hw⟩
  choose w hw using hex
  refine ⟨w, ⟨hw, fun z => by rw [hw, hε]⟩, ?_⟩
  exact fun v hv => funext fun z => (hunit z).mul_left_cancel ((hv.1 z).trans (hw z).symm)

/-- Signed stabilizer identities imply the multiplicity formula in a
fiber of the forgetful map. No invertibility assumption on the finite
automorphism group is needed. -/
theorem padic_fiber [DecidableEq E] [Fintype H] (g : Good n a s q N C)
    (hp : p ∣ remaining n q C) (hk : Fintype.card k = q)
    (φ : B →+* k) (hφ : Function.Surjective φ)
    (G : Type*) [Group G] [Fintype G] [MulAction G H]
    (i : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective i)
    (m : H → E) (w : E → ℤ_[p]) (b : ℤ_[p])
    (ho : ∀ d d', m d' = m d ↔ d' ∈ orbit G d)
    (hw : ∀ d, (Nat.card (stabilizer G d):ℤ_[p]) * w (m d) = (Nat.card G:ℤ_[p]) * b)
    {z : E} (hz : z ∈ Set.range m) :
    w z = ((Finset.univ.filter fun d => m d = z).card:ℤ_[p]) * b := by
  classical
  obtain ⟨d, rfl⟩ := hz
  refine weight_of_orbit G m w b ho ?_ ?_ d
  · simpa only [Nat.card_eq_fintype_card] using g.padic_stabilizer_unit hp hk φ hφ i hi
  · simpa only [Nat.card_eq_fintype_card] using hw

end Stabilizers

section Flags

variable {E X : Type*} [Fintype E]

/-- A signed reciprocal stabilizer weight is a unit. Both normalization
signs are permitted and the stabilizer need not have bounded size. -/
theorem weight_unit {w : ℤ_[p]} {d : ℕ} (heq : ((d:ℤ_[p]) * w)^2 = 1) :
    IsUnit w :=
  (IsUnit.mul_iff.mp (IsUnit.of_pow_eq_one heq (by decide))).2

/-- The primitive coordinate is tested against its entire central orbit.
The ambient space need only contain the orbit indicators. -/
theorem padic_orbit_test (g : Good n a s q N C) (hp : p ∣ remaining n q C)
    (G : Type*) [Group G] [MulAction G E] [Fintype G] (hg : Fintype.card G ≤ q^C)
    (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p]))
    (horb : ∀ z : E, orbitIndicator G z ∈ ι.range)
    (w : E → ℤ_[p]) (den : E → ℕ) (hw : ∀ z, ((den z:ℤ_[p])*w z)^2 = 1)
    (hwc : ∀ (k : G) z, w (k • z) = w z)
    {v : V} (hvc : ∀ (k : G) z, ι v (k • z) = ι v z)
    (src dst : E → X) (σ : E → ℤ_[p]) (F : X → ℤ_[p])
    (hv : ∀ z, ι v z = F (src z) - σ z * F (dst z))
    (height : X → ℤ) (B : ℤ) (hb : ∀ x, B < height x → F x = 0)
    (hrise : ∀ x, height x ≤ B → ∃ z, src z = x ∧ height x < height (dst z))
    {x : X} (hx : F x = 1) :
    ∃ z : V, IsUnit (weighted w (ι v) (ι z)) := by
  have hx' : IsUnit (F x) := by rw [hx]; exact isUnit_one
  obtain ⟨r, hr⟩ := primitive_by_height src dst σ F height B hb hrise hx'
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (horb r)
  refine ⟨z, ?_⟩
  rw [hz]
  exact orbit_unit w (ι v) r (fun k => hwc k r) (fun k => hvc k r)
    (g.padic_unit Fintype.card_pos hg hp) (weight_unit (hw r)) ((hv r).symm ▸ hr)

variable [DecidableEq E] [Fintype X] [DecidableEq X]

/-- Finite flag data at a degree-two place. Each direction is counted
with its multiplicity, even when several have the same image. The
denominator identity allows signed reciprocal stabilizer weights. -/
structure PadicFlags (q : ℕ) (u : ℤ_[p]ˣ) (E X H : Type*)
    [Fintype E] [DecidableEq E] [Fintype H] where
  w : E → ℤ_[p]
  den : E → ℕ
  weight : ∀ z, ((den z:ℤ_[p])*w z)^2 = 1
  b : X → ℤ_[p]
  src : E → X
  dst : E → X
  σ : E → ℤ_[p]
  F : X → ℤ_[p]
  directions : Fintype.card H = q^2 + 1
  fibers : ∀ x, F x ≠ 0 → ∃ m : H → E, (∀ d, src (m d) = x) ∧
    (∀ z, src z = x → w z = ((Finset.univ.filter fun d => m d = z).card:ℤ_[p]) * b x) ∧
    (∑ d, σ (m d) * F (dst (m d))) = eigen (q:ℤ_[p]) u 1 * F x
  height : X → ℤ
  bound : ℤ
  support : ∀ x, bound < height x → F x = 0
  rise : ∀ x, height x ≤ bound → ∃ z, src z = x ∧ height x < height (dst z)
  normalized : ∃ x, F x = 1

namespace PadicFlags

variable {H : Type*} [Fintype H] (P : PadicFlags q u E X H)

theorem degeneracy (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p])) (W : Module.End ℤ_[p] V)
    {f : V} (hsrc : ι f = P.F ∘ P.src)
    (hdst : ι (W f) = fun r => P.σ r * P.F (P.dst r)) :
    weighted P.w (ι f) (ι f) = ((q:ℤ_[p])^2 + 1) * weighted P.b P.F P.F ∧
    weighted P.w (ι f) (ι (W f)) = eigen (q:ℤ_[p]) u 1 * weighted P.b P.F P.F := by
  rw [hsrc, hdst]
  have h := signed_degeneracy H P.w P.b P.src P.dst P.σ P.F (eigen (q:ℤ_[p]) u 1) P.fibers
  rwa [P.directions, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h

omit [Fintype X] [DecidableEq X] in
theorem primitive (g : Good n a s q N C) (hp : p ∣ remaining n q C)
    (G : Type*) [Group G] [MulAction G E] [Fintype G] (hg : Fintype.card G ≤ q^C)
    (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p]))
    (horb : ∀ z : E, orbitIndicator G z ∈ ι.range)
    (hwc : ∀ (k : G) z, P.w (k • z) = P.w z)
    {v : V} (hvc : ∀ (k : G) z, ι v (k • z) = ι v z)
    (W : Module.End ℤ_[p] V) {f : V} (hv : v = f - W f)
    (hsrc : ι f = P.F ∘ P.src) (hdst : ι (W f) = fun r => P.σ r * P.F (P.dst r)) :
    ∃ z : V, IsUnit (weighted P.w (ι v) (ι z)) := by
  obtain ⟨x, hx⟩ := P.normalized
  refine padic_orbit_test g hp G hg ι horb P.w P.den P.weight hwc hvc P.src P.dst P.σ P.F
    ?_ P.height P.bound P.support P.rise hx
  intro z
  rw [hv, map_sub, hsrc, hdst]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- Signed reversal of flags supplies the involution, its adjoint and
the second degeneracy map simultaneously. -/
theorem reversal (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p])) (hi : Function.Injective ι)
    (W : Module.End ℤ_[p] V) (r : E ≃ E) (hr : Function.Involutive r)
    (hsrc : ∀ z, P.src (r z) = P.dst z)
    (hw : ∀ z, P.w (r z) = P.w z) (hσ : ∀ z, P.σ (r z) = P.σ z)
    (hσ₂ : ∀ z, P.σ z ^ 2 = 1)
    (hop : ∀ v z, ι (W v) z = P.σ z * ι v (r z)) :
    Function.Involutive W ∧
    (∀ x y, weighted P.w (ι (W x)) (ι y) = weighted P.w (ι x) (ι (W y))) ∧
    ∀ f, ι f = P.F ∘ P.src → ι (W f) = fun z => P.σ z * P.F (P.dst z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply hi
    funext z
    rw [hop, hop, hr, hσ, ← mul_assoc, ← sq, hσ₂, one_mul]
  · intro x y
    rw [funext (hop x), funext (hop y)]
    exact signed_swap P.w P.σ r hr (fun z => by rw [hw, hσ]) _ _
  · intro f hf
    funext z
    rw [hop, hf, Function.comp_apply, hsrc]

/-- Derive the congruence over the full prime power from signed flag counts,
adjoints on an algebra generating set, and multiplicity one in the generic
fiber. Only the two auxiliary operators need to have equal constant terms. -/
theorem annihilator (g : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4)
    (G : Type*) [Group G] [MulAction G E] [Fintype G] (hg : Fintype.card G ≤ q^C)
    (ι : V →ₗ[ℤ_[p]] (E → ℤ_[p])) (j : S →ₗ[ℤ_[p]] V)
    (horb : ∀ z : E, orbitIndicator G z ∈ ι.range)
    (hwc : ∀ (k : G) z, P.w (k • z) = P.w z)
    {h : S} {f : V} (hvc : ∀ (k : G) z, ι (j h) (k • z) = ι (j h) z)
    {I : Type*} (v : I → T) (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (hadj : ∀ i x y, weighted P.w (ι (j (ρ (v i) x))) (ι (j y)) =
      weighted P.w (ι (j x)) (ι (j (ρ (v i) y))))
    (C₀ : V →ₗ[ℤ_[p]] D) (W T₂ T₃ : Module.End ℤ_[p] V)
    (hs : ∀ z, C₀ z = 0 → W z = -z → z ∈ j.range)
    (hw : Function.Involutive W)
    (hcomm : ∀ z, W ((T₂-T₃) z) = (T₂-T₃) (W z))
    (hconst : ∀ z, C₀ (T₂ z) = C₀ (T₃ z))
    (hwAdj : ∀ x y, weighted P.w (ι (W x)) (ι y) = weighted P.w (ι x) (ι (W y)))
    (hLAdj : ∀ x y, weighted P.w (ι ((T₂-T₃) x)) (ι y) =
      weighted P.w (ι x) (ι ((T₂-T₃) y)))
    {U : Type*} [AddCommGroup U] [Module ℚ_[p] U] [Module ℤ_[p] U]
    [IsScalarTower ℤ_[p] ℚ_[p] U]
    (i : S →ₗ[ℤ_[p]] U) (hi : Function.Injective i) (M : Submodule ℚ_[p] U)
    (hM : Module.finrank ℚ_[p] M = 1)
    (hmem : ∀ x, Eigen χ ρ x → i x ∈ M) (heig : Eigen χ ρ h)
    (hdef : j h = f - W f)
    (hsrc : ι f = P.F ∘ P.src) (hdst : ι (W f) = fun r => P.σ r * P.F (P.dst r))
    (h₂ : T₂ (j h) = eigen (q:ℤ_[p]) u 2 • j h)
    (h₃ : T₃ (j h) = eigen (q:ℤ_[p]) u 3 • j h) :
    ∀ t ∈ Module.annihilator T (Cotangent.I χ),
      algebraMap ℤ_[p] (ZMod (p^e)) (χ t) = 0 := by
  have hp := (dvd_pow_self p he.ne').trans hd
  obtain ⟨z, hz⟩ := P.primitive g hp G hg ι horb hwc hvc W hdef hsrc hdst
  have hn : h ≠ 0 := by
    intro hzero
    exact hz.ne_zero (by rw [hzero, map_zero, map_zero, map_zero, LinearMap.zero_apply])
  have hline := line_of_rank_one i hi M hM hmem heig hn
  obtain ⟨hdiag, hcross⟩ := P.degeneracy ι W hsrc hdst
  let b := (weighted P.w).compl₁₂ ι ι
  have ha := adjoint_of_generators (b.compl₁₂ j j) ρ v hgen hadj
  refine padic_old_line_bound g he hd hu b j ha C₀ W (T₂ - T₃) hs hw hcomm
    (difference_kills C₀ T₂ T₃ hconst) hwAdj hLAdj hline heig hdef hdiag hcross ?_ hz
  rw [LinearMap.sub_apply, h₂, h₃, sub_smul]

end PadicFlags
end Flags
end BinaryHecke.Old
