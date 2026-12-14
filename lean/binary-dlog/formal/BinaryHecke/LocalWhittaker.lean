import BinaryHecke.Whittaker

/-!
# Averaging the two local modification branches

For an extension with subline O(−A), index-v modifications have one
direction along the subline and q_v transverse directions. Here X, Y, Z
model H¹ of O(−A), O(−A−v), O(−A+v) respectively, and U models the
residue field at v. The input is the pointwise decomposition into
these directions and the pullback of the sections inducing the phases.

No division by a nonunit or assumption on the size of any fiber is
needed. In particular the same argument treats the exceptional degree
zero case, where several transverse directions may give the same
extension class.
-/

namespace BinaryHecke.Whittaker

open Fourier

variable {k R : Type*} [Field k] [CommRing R]
  {X Y Z U : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup U]
  [Module k X] [Module k Y] [Module k Z] [Module k U]

/-- A splitting of pushforward and an exact connecting map parametrize
the transverse modifications surjectively, allowing multiplicities. -/
theorem transverse_exact (p : Y →ₗ[k] X) (δ : U →ₗ[k] Y)
    (hp : Function.Surjective p) (hδ : LinearMap.range δ = LinearMap.ker p) :
    ∃ L : X × U →ₗ[k] Y, Function.Surjective L ∧ ∀ x t, p (L (x,t)) = x := by
  obtain ⟨σ,hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs : ∀ x, p (σ x) = x := fun x => DFunLike.congr_fun hσ x
  refine ⟨σ.coprod δ, ?_, ?_⟩
  · intro y
    have hy : y - σ (p y) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker,map_sub,hs,sub_self]
    rw [← hδ] at hy
    obtain ⟨t,ht⟩ := hy
    refine ⟨(p y,t), ?_⟩
    change σ (p y) + δ t = y
    rw [ht,add_sub_cancel]
  · intro x t
    have ht : δ t ∈ LinearMap.ker p := hδ ▸ LinearMap.mem_range_self δ t
    change p (σ x + δ t) = x
    rw [map_add,hs,LinearMap.mem_ker.mp ht,add_zero]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

omit [Fintype Z] in
/-- A non-descending frequency has zero average on the aligned branch. -/
theorem vanishing_aligned {ψ : k → R} (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (s : X →ₗ[k] Z) (α : X →ₗ[k] k)
    (h : ¬LinearMap.ker s ≤ LinearMap.ker α) (H : Z → R) :
    ∑ x, ψ (α x) * H (s x) = 0 := by
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp h
  rw [SetLike.mem_coe,LinearMap.mem_ker] at hb
  rw [SetLike.mem_coe,LinearMap.mem_ker] at hb'
  obtain ⟨u,hu⟩ := hψ.minus
  let z := (u / α b) • b
  have hz : s z = 0 := by
    unfold z
    rw [map_smul,hb,smul_zero]
  have hz' : ψ (α z) = -1 := by
    unfold z
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hb',hu]
  apply h₂.mul_right_eq_zero.mp
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  symm
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro w
  change -(ψ (α w) * H (s w)) = ψ (α (z+w)) * H (s (z+w))
  rw [map_add,map_add,hz,zero_add,hψ.add,hz',neg_one_mul,neg_mul]

variable [Fintype k] [CharP k 2]

/-- A surjective linear pullback preserves normalized averages. -/
theorem pullback_mean (h₂ : IsUnit (2:R)) (p : X →ₗ[k] Y)
    (hp : Function.Surjective p) (g : Y → R) {m : R}
    (hg : ∑ y, g y = (Fintype.card Y:R) * m) :
    ∑ x, g (p x) = (Fintype.card X:R) * m := by
  have hx (y : Y) : ∑ x, g (p x) = ∑ x, g (y + p x) := by
    obtain ⟨z,rfl⟩ := hp y
    symm
    apply Fintype.sum_equiv (Equiv.addLeft z)
    intro w
    change g (p z + p w) = g (p (z+w))
    rw [map_add]
  have hy (x : X) : ∑ y, g (y + p x) = ∑ y, g y := by
    exact Fintype.sum_equiv (Equiv.addRight (p x)) _ _ (fun _ => rfl)
  apply (space_unit (k:=k) (X:=Y) h₂).mul_left_cancel
  calc
    _ = ∑ y, ∑ x, g (y + p x) := by
      simp only [← hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = (Fintype.card X:R) * ((Fintype.card Y:R) * m) := by
      rw [Finset.sum_comm]
      simp only [hy,hg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = _ := by ring

/-- The transverse contribution is |U| times the next coefficient,
independently of the kernel of the connecting map. -/
theorem transverse_mean (h₂ : IsUnit (2:R)) (ψ : k → R)
    (L : X × U →ₗ[k] Y) (hL : Function.Surjective L)
    (α : X →ₗ[k] k) (β : Y →ₗ[k] k)
    (hβ : ∀ x t, β (L (x,t)) = α x)
    (G : Y → R) {m : R}
    (hG : ∑ y, ψ (β y) * G y = (Fintype.card Y:R) * m) :
    ∑ x, ψ (α x) * ∑ t, G (L (x,t)) =
      (Fintype.card X:R) * ((Fintype.card U:R) * m) := by
  have h := pullback_mean h₂ L hL (fun y => ψ (β y) * G y) hG
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_assoc] at h
  simpa only [hβ,Finset.mul_sum] using h

/-- The second branch survives precisely for a descending phase. The
non-descending case does not require computing a previous coefficient. -/
theorem aligned_mean (h₂ : IsUnit (2:R)) {ψ : k → R} (hψ : Sign ψ)
    (s : X →ₗ[k] Z) (hs : Function.Surjective s)
    (α : X →ₗ[k] k) (H : Z → R) {m c ω : R}
    (hc : (c = ω ∧ ∃ γ : Z →ₗ[k] k, (∀ x, γ (s x) = α x) ∧
        ∑ z, ψ (γ z) * H z = (Fintype.card Z:R) * m) ∨
      (c = 0 ∧ ¬LinearMap.ker s ≤ LinearMap.ker α)) :
    ∑ x, ψ (α x) * (ω * H (s x)) = (Fintype.card X:R) * (c * m) := by
  have he : ∑ x, ψ (α x) * (ω * H (s x)) =
      ω * ∑ x, ψ (α x) * H (s x) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun x => mul_left_comm _ _ _
  rw [he]
  rcases hc with ⟨rfl, γ, hγ, hH⟩ | ⟨rfl,hn⟩
  · have h := pullback_mean h₂ s hs (fun z => ψ (γ z) * H z) hH
    simp only [hγ] at h
    rw [h,mul_left_comm]
  · rw [vanishing_aligned h₂ hψ s α hn H,mul_zero,zero_mul,mul_zero]

/-- Pointwise modification counts imply the normalized Whittaker
recursion with coefficient |U|, and correction c=ω or 0. -/
theorem local_value (h₂ : IsUnit (2:R)) {ψ : k → R} (hψ : Sign ψ)
    (L : X × U →ₗ[k] Y) (hL : Function.Surjective L)
    (s : X →ₗ[k] Z) (hs : Function.Surjective s)
    (α : X →ₗ[k] k) (β : Y →ₗ[k] k)
    (hβ : ∀ x t, β (L (x,t)) = α x)
    (F : X → R) (G : Y → R) (H : Z → R) {m m' m'' c ω : R}
    (hpt : ∀ x, F x = (∑ t, G (L (x,t))) + ω * H (s x))
    (hF : ∑ x, ψ (α x) * F x = (Fintype.card X:R) * m)
    (hG : ∑ y, ψ (β y) * G y = (Fintype.card Y:R) * m')
    (hc : (c = ω ∧ ∃ γ : Z →ₗ[k] k, (∀ x, γ (s x) = α x) ∧
        ∑ z, ψ (γ z) * H z = (Fintype.card Z:R) * m'') ∨
      (c = 0 ∧ ¬LinearMap.ker s ≤ LinearMap.ker α)) :
    m = (Fintype.card U:R) * m' + c * m'' := by
  apply (space_unit (k:=k) (X:=X) h₂).mul_left_cancel
  rw [← hF]
  simp only [hpt,mul_add,Finset.sum_add_distrib]
  rw [transverse_mean h₂ ψ L hL α β hβ G hG, aligned_mean h₂ hψ s hs α H hc]

/-- On the constant term both branches survive. No character or
nondegeneracy hypothesis is required. -/
theorem constant_term (h₂ : IsUnit (2:R))
    (L : X × U →ₗ[k] Y) (hL : Function.Surjective L)
    (s : X →ₗ[k] Z) (hs : Function.Surjective s)
    (F : X → R) (G : Y → R) (H : Z → R) {g h ω : R}
    (hpt : ∀ x, F x = (∑ t, G (L (x,t))) + ω * H (s x))
    (hG : ∑ y, G y = (Fintype.card Y:R) * g)
    (hH : ∑ z, H z = (Fintype.card Z:R) * h) :
    ∑ x, F x = (Fintype.card X:R) * ((Fintype.card U:R) * g + ω * h) := by
  have h₁ := pullback_mean h₂ L hL G hG
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul] at h₁
  simp only [hpt,Finset.sum_add_distrib,← Finset.mul_sum,h₁,pullback_mean h₂ s hs H hH]
  ring

/-- For two linearly equivalent places the target extension spaces
can be identified. The two source correspondences can be different.
Their difference has zero constant term. -/
theorem constant_difference (h₂ : IsUnit (2:R))
    (L L' : X × U →ₗ[k] Y) (hL : Function.Surjective L) (hL' : Function.Surjective L')
    (s s' : X →ₗ[k] Z) (hs : Function.Surjective s) (hs' : Function.Surjective s')
    (F F' : X → R) (G : Y → R) (H : Z → R) {ω : R}
    (hpt : ∀ x, F x = (∑ t, G (L (x,t))) + ω * H (s x))
    (hpt' : ∀ x, F' x = (∑ t, G (L' (x,t))) + ω * H (s' x)) :
    ∑ x, (F x - F' x) = 0 := by
  obtain ⟨a,ha⟩ := space_unit (k:=k) (X:=Y) h₂
  obtain ⟨b,hb⟩ := space_unit (k:=k) (X:=Z) h₂
  have hG : ∑ y, G y = (Fintype.card Y:R) * (↑a⁻¹ * ∑ y, G y) := by
    rw [← ha,← mul_assoc,Units.mul_inv,one_mul]
  have hH : ∑ z, H z = (Fintype.card Z:R) * (↑b⁻¹ * ∑ z, H z) := by
    rw [← hb,← mul_assoc,Units.mul_inv,one_mul]
  rw [Finset.sum_sub_distrib,constant_term h₂ L hL s hs F G H hpt hG hH,
    constant_term h₂ L' hL' s' hs' F' G H hpt' hG hH, sub_self]

end BinaryHecke.Whittaker
