import BinarySecant.RatioReport

/-!
# Exact acceptance criterion for the ratio verifier

For any fixed projected logarithm the check passes precisely when the
listed coordinates are its affine image under one unit multiplier and
one additive constant. This gives equivalence of the two ratio and
offset recovery procedures even on a malformed table.
-/

namespace BinarySecant.RatioReport

open BinaryHermite BinaryKummer BinaryHecke
open BinaryHermite.Square (remaining)
open BinaryHermite.Family (positions units units_spec points points_iff shift_ne)

variable {K E F G : Type*} [Field K] {n a q s d N L : ℕ}
  {Ω : Finset K} {α A c : K} {zs : List K} {recover : (K → K) → ℕ}

/-- Two choices of generator in the same projected subgroup have
coordinates related by one unit. -/
theorem change_base (W : Projection K N L) (hL : 0 < L) {g : K} (hg : orderOf g=L) :
    ∃ u : ZMod L, IsUnit u ∧ ∀ (x : K) (t : ZMod L), x ≠ 0 →
      g^t.val=x^(N/L) → t=u*W.log x := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr hg
  obtain ⟨j,_,hj⟩ := hprim.eq_pow_of_pow_eq_one W.pow
  have hc : j.Coprime L := (hprim.pow_iff_coprime hL j).mp
    (by rw [hj]; exact IsPrimitiveRoot.iff_orderOf.mpr W.order)
  refine ⟨j,(ZMod.isUnit_iff_coprime _ _).mpr hc,?_⟩
  intro x t hx ht
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (hg.symm ▸ hL)
  have he : g^t.val=g^(j*(W.log x).val) := by rw [pow_mul,hj,ht,W.value x hx]
  have hmod := hf.pow_eq_pow_iff_modEq.mp he
  rw [hg] at hmod
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

/-- The condition is restricted to the listed samples. -/
def Affine (Ω : Finset K) (α : K) (log : K → ZMod L) (W : Projection K N L) : Prop :=
  ∃ u b, IsUnit u ∧ ∀ z ∈ Ω, log z = u*W.log (α+z)+b

variable [DecidableEq K] [Fintype K]

section Ordinary

variable (P : Square n a q d)
  (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
  (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K=q^d)
  (hc : ∀ z ∈ Ω, z ∈ zs) (log : K → ZMod (remaining n q))
  (x y : K) (W : Projection K (q^d-1) (remaining n q))

include hrec hα hn hK hc

theorem checked_iff :
    (checked P Ω α recover zs log x y).1.isSome=true ↔
      ∃ u, IsUnit u ∧ ∀ z ∈ Ω, log z = u*W.log (α+z) := by
  refine ⟨?_,checked_accept P hrec hα hn hK hc log x y W⟩
  intro hs
  dsimp only [checked] at hs
  split at hs
  next h =>
    have hv := (BinaryTwo.VerifyCost.verify_eq P Ω α hn hK id log zs hc).symm.trans h
    have hm : 0 < Square.smooth n q * remaining n q := by rw [P.smooth_mul]; exact P.M_pos
    have hb : Square.norm n q d * (Square.smooth n q * remaining n q) = q^d-1 := by
      rw [P.smooth_mul,P.norm_mul]
    obtain ⟨g,hg,hval⟩ := (Normalize.verify_iff hrec.separates hα
      (Normalize.periods hn (by rw [hK])) hm P.norm_pos hb _ _ (Scalars.indices_cover hc)).mp hv
    obtain ⟨u,hu,he⟩ := change_base W P.remaining_pos hg
    refine ⟨u,hu,?_⟩
    intro z hz
    apply he _ _ (hn _ hz)
    have ht := hval ⟨z,hz⟩
    rw [BinaryHermite.Normalize.bases,← pow_mul,← P.projection_power] at ht
    exact ht
  next => contradiction

end Ordinary

section Ratios

variable (P : Square n a q d)
  (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
  (hn : ∀ z ∈ Ω, α+z ≠ 0) (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω)
  (log : K → ZMod (remaining n q)) (hK : Fintype.card K=q^d)
  (x y : K) (W : Projection K (q^d-1) (remaining n q))

include hrec hα hn hzs hK

theorem ratios_iff :
    (ratios P α recover zs log x y).1.isSome=true ↔ Affine Ω α log W := by
  refine ⟨?_,ratios_accept P hrec hα hn hzs log hK x y W⟩
  intro hr
  have hd := scale_ne P hrec hn hzs
  obtain ⟨u,hu,h⟩ := (checked_iff P (decoder_spec hrec hzs hd log) (mul_ne_zero hα hd)
    (scaled_ne hn hzs hd log) hK (fun _ => List.mem_toFinset.mp)
    (lookup (entries _ zs log)) x y W).mp hr
  let z₀ := zs.head?.getD 0
  have h₀ := anchor P hrec hzs
  refine ⟨u,log z₀-u*W.log (α+z₀),hu,?_⟩
  intro z hz
  have hz' := (hzs z).mpr hz
  have hm : z*scale α zs ∈ (scaled (scale α zs) zs log).toFinset := by
    rw [scaled_eq,List.mem_toFinset]
    exact List.mem_map.mpr ⟨z,hz',rfl⟩
  have he := h _ hm
  rw [entry_eq hd log hz',← add_mul,scale,← div_eq_mul_inv,
    ← Shifted.ratio_log W (hn z hz) (hn _ h₀),mul_sub] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold z₀
  ring

theorem normalized_iff :
    (checked P Ω α recover zs (ShiftedCost.normalizeList α recover (q^d-1) zs log) x y).1.isSome
      = true ↔ Affine Ω α log W := by
  rw [checked_iff P hrec hα hn hK (fun z => (hzs z).mpr) _ x y W]
  constructor
  · rintro ⟨u,hu,h⟩
    let j := recover (ShiftedCost.cache α (q^d-1) zs log).read / ((q^d-1)/remaining n q)
    exact ⟨u,log (zs.head?.getD 0) - (j : ZMod _),hu,
      fun z hz => sub_eq_iff_eq_add.mp (h z hz)⟩
  · rintro ⟨u,b,hu,h⟩
    have h₁ := P.q_large
    have h₂ := Nat.le_self_pow P.N_pos.ne' q
    exact ⟨u,hu,ShiftedCost.normalizeList_eq W (by omega) P.full_order_dvd hrec hα hn hzs h⟩

/-- The implementation that skips the additional recovery preserves
rejections, failures, least exponents and exact base orders. -/
theorem ratios_eq_normalized (hx : x^(2^n-1)=1) (hy : y^(2^n-1)=1) :
    (ratios P α recover zs log x y).1 =
      (checked P Ω α recover zs (ShiftedCost.normalizeList α recover (q^d-1) zs log) x y).1 := by
  obtain ⟨W⟩ := P.projection_exists hK
  have he := (ratios_iff P hrec hα hn hzs log hK x y W).trans
    (normalized_iff P hrec hα hn hzs log hK x y W).symm
  cases ha : (ratios P α recover zs log x y).1 with
  | none =>
    rw [ha] at he
    cases hb : (checked P Ω α recover zs (ShiftedCost.normalizeList α recover (q^d-1) zs log) x y).1 with
    | none => rfl
    | some r => simp [hb] at he
  | some r =>
    have ha' := he.mp (by rw [ha]; rfl)
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ha'
    have hv := ratios_sound P hrec hα hn hzs log hK x y hx hy r ha
    have hw := checked_sound P hrec hα hn hK (fun z => (hzs z).mpr) _ x y hx hy t ht
    rw [ht,hv.unique hw]

end Ratios
section Samples

variable [CharP K 2] [AddCommGroup E] [Field F] [DecidableEq F]
  (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
  (hA : A^(s*s)=A) (hc : c^(s*s)=c) (e : F →+* K) (idx : F ≃ Fin (s*s))
  (log : K → ZMod (remaining n (s*s))) (hK : Fintype.card K=(s*s)^d)
  (W : Projection K ((s*s)^d-1) (remaining n (s*s)))

include hA hc hK

theorem accepted_iff (x y : K) :
    (report sz P D A c e idx log x y).1.isSome = true ↔
      Affine (positions (s*s) (units e idx) A c) D.alpha log W :=
  ratios_iff P ((BinaryTwo.decoder sz).spec P D hA hc e idx) (Samples.alpha_ne D P.q_pos)
    (shift_ne D (units_spec e idx) A c) (points_iff e idx A c) log hK x y W

variable [Field G] [Fintype G] (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hG hx hy

theorem result_iff (r : Report) :
    (report sz P D A c e idx log (f x) (f y)).1 = some r ↔
      Affine (positions (s*s) (units e idx) A c) D.alpha log W ∧ Report.Valid x y r := by
  constructor
  · intro hr
    exact ⟨(accepted_iff sz P D hA hc e idx log hK W (f x) (f y)).mp (by rw [hr]; rfl),
      sound sz P D hA hc e idx log hK hG f x y hx hy r hr⟩
  · rintro ⟨ht,hv⟩
    obtain ⟨t,hr,hw⟩ := complete sz P D hA hc e idx log hK hG f x y hx hy W ht
    rw [hr,hw.unique hv]

end Samples
end BinarySecant.RatioReport
