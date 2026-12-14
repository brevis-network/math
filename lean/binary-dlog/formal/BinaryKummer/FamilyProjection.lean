import BinaryKummer.FamilyCRT

/-!
# Linear coordinates on a projected part of the Kummer group

All constants from the coefficient field disappear in the projection
because the projected order is coprime to `q²-1`. Consequently the
algorithm needs neither a generator nor a table of constant logarithms.
-/

namespace BinaryKummer.Family

open BinaryLog

variable {a s q b j m S : ℕ} {I L K : Type*} [Field I] [Field L] [Field K]

/-- Coordinates of the shifts, up to a common scaling. Both arguments
of `rootsAt` are points of the norm-one circle. -/
def shiftCoords [Fintype L] [DecidableEq L] (q j : ℕ) (e : I →+* L)
    (ω : L) (v : L → ZMod m) (y : I) : ZMod m :=
  (∑ w ∈ rootsAt j (ratio q ω (e y)), v w) - ∑ w ∈ rootsAt j 1, v w

/-- Turn shift coordinates into coordinates of the two-factor sample. -/
def normCoords (s : ℕ) (w : I → ZMod m) (y : I) : ZMod m :=
  (w y - w 0) + (w (y^s) - w 0)

theorem Coordinates.norm [NeZero m] {w : I → ZMod m} {e : I →+* K}
    {β : K} {r : ℕ} (hw : Coordinates w (fun y => (β + e y)^r))
    (hβ : β ≠ 0) (s : ℕ) :
    Coordinates (normCoords s w) (fun y => normBase s e β⁻¹ y ^ r) := by
  obtain ⟨ρ,hρ,hv⟩ := hw
  dsimp only at hv
  have hone (y : I) : ρ^(w y - w 0).val = (1+β⁻¹*e y)^r := by
    rw [pow_coord_sub hρ,hv,hv,map_zero,add_zero,← div_pow,div_eq_mul_inv,add_mul,
      mul_inv_cancel₀ hβ,mul_comm (e y)]
  refine ⟨ρ,hρ, fun y => ?_⟩
  dsimp only
  rw [normCoords,pow_coord_add hρ,hone,hone,map_pow,← mul_pow,normBase]

variable [Fintype L] [DecidableEq L] [CharP K 2] [NeZero m]

theorem projected_roots (p : Parameters a s q b j) (f : L →+* K)
    (hL : Fintype.card L = q^2) {θ ρ : K} {r : ℕ} {v : L → ZMod m}
    (hρ : ρ^m = 1) (hv : ∀ w, ρ ^ (v w).val = (θ + f w)^r)
    {z : L} (hz : z^(q+1) = 1) :
    ρ ^ (∑ w ∈ rootsAt j z, v w).val = (θ^j + f z)^r := by
  rw [pow_coord_sum hρ,linear_prod p f hL θ hz,← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun w _ => hv w)

variable [Fintype I] [CharP L 2]

theorem Coordinates.shift (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    {v : L → ZMod m} {r : ℕ} (hv : Coordinates v (fun w => (θ + f w)^r))
    (hc : q^2-1 ∣ r) :
    Coordinates (shiftCoords q j e ω v)
      (fun y => (beta q j θ (f ω) + (f.comp e) y)^r) := by
  obtain ⟨ρ,hρ,hv⟩ := hv
  have hω : ω^(q^2) = ω := by rw [← hL,FiniteField.pow_card]
  have hωq : ω^q ≠ ω := fun he => t.moves (by rw [← map_pow, he])
  refine ⟨ρ,hρ,fun y => ?_⟩
  dsimp only
  have hy : (e y)^q = e y := by rw [← map_pow,← hI,FiniteField.pow_card]
  have hconst : (f (e y + ω^q))^r = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one _ (ratio_denom hω hωq hy)
    rw [hL] at h
    obtain ⟨d, hd⟩ := hc
    rw [hd, ← map_pow, pow_mul, h, one_pow, map_one]
  rw [shiftCoords,pow_coord_sub hρ,
    projected_roots p f hL hρ hv (ratio_norm p hω hωq hy),
    projected_roots p f hL hρ hv (one_pow (q+1) : (1:L)^(q+1) = 1),
    map_one,RingHom.comp_apply,beta_shift p f t hω hωq hy,div_pow,mul_pow,hconst,one_mul]

/-- The hard projected table of linear factors gives the corresponding
projected table of quadratic samples, retaining the subfield index. -/
theorem Coordinates.transfer (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m}
    (hv : Coordinates v (fun w => (θ + f w)^(big q / m))) :
    Coordinates (normCoords s (shiftCoords q j e ω v))
      (fun y => normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ (cut s q b * S)) := by
  have hm : m ∣ small s b := hsplit.symm ▸ dvd_mul_left _ _
  rw [← p.projection_eq hsplit]
  exact (hv.shift p hI hL e t (p.const_dvd hm hc)).norm (t.beta_ne_zero p) s

end BinaryKummer.Family
