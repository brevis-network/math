import BinarySecant.ShiftedCost
import BinaryTwo.VerifyCost
import BinaryTwo.Log

/-!
# Two-target recovery using ratios, without decoding the offset

Choose the first listed sample z₀ and put δ = (α+z₀)⁻¹. Replace the
positions by zδ and the base by αδ. The shifted labels, after subtracting
the entry at z₀, are now relative logarithms of αδ + zδ. The power
decoder reads exactly the original factors because (αδ)⁻¹(zδ) = α⁻¹z.

The verified routine uses binary powers throughout. There is one
power recovery for each target, with no preliminary recovery of a
common additive constant. Each projected entry is stored once.
-/

namespace BinarySecant.RatioReport

open BinaryHermite BinaryKummer BinaryHecke
open BinaryHermite.Square (remaining)
open BinaryHermite.Family (positions units units_spec points points_iff points_length shift_ne)
open BinaryTwo.ReportCost (products pair pair_eq pair_standard)

variable {K E F G : Type*} [Field K] [DecidableEq K] {n a q s d N L : ℕ}
  {Ω : Finset K} {α δ A c : K} {zs : List K} {recover : (K → K) → ℕ}

section Ordinary

/-- The usual verified calculation on any list of relative coordinates. -/
def checked (P : Square n a q d) (Ω : Finset K) (α : K) (recover : (K → K) → ℕ)
    (zs : List K) (log : K → ZMod (remaining n q)) (x y : K) : Option Report × ℕ :=
  let v := BinaryTwo.VerifyCost.verify P Ω α id log zs
  let cost := products v.2 + (Scalars.indices Ω zs).length
  if v.1 then
    let r := pair P Ω zs recover (Normalize.large Ω id log) x y
    (some r.1,cost + products r.2)
  else (none,cost)

theorem checked_cost (P : Square n a q d) (Ω : Finset K) (α : K)
    (recover : (K → K) → ℕ) (zs : List K) (log : K → ZMod (remaining n q))
    (x y : K) (hn : 4 ≤ n) (hq : q ≤ 2^14*n^2) (hz : zs.length ≤ q)
    (hc : ∀ z ∈ Ω, z ∈ zs) :
    (checked P Ω α recover zs log x y).2 ≤ 2^22*n^4 := by
  have hv := BinaryTwo.VerifyCost.verify_cost P Ω α id log zs hz
  have ht := (pair_standard hn P hq Ω zs hc hz recover id log x y).2
  dsimp only [checked]
  split
  · exact (Nat.add_le_add hv ht).trans (BinaryTwo.VerifyCost.overall P hn hq)
  · exact (hv.trans (Nat.le_add_right _ _)).trans (BinaryTwo.VerifyCost.overall P hn hq)

variable [Fintype K] (P : Square n a q d)
  (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
  (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K=q^d)
  (hc : ∀ z ∈ Ω, z ∈ zs) (log : K → ZMod (remaining n q))
  (x y : K) (hx : x^(2^n-1)=1) (hy : y^(2^n-1)=1)
include hrec hα hn hK hc

include hx hy in
theorem checked_sound (r : Report) (hr : (checked P Ω α recover zs log x y).1 = some r) :
    Report.Valid x y r := by
  dsimp only [checked] at hr
  split at hr
  next hv =>
    rw [← Option.some.inj hr,pair_eq P Ω zs hc]
    have hv' := (BinaryTwo.VerifyCost.verify_eq P Ω α hn hK id log zs hc).symm.trans hv
    exact P.pairReport_verified hrec hα hn hK id log zs hc hv' x y hx hy
  next => contradiction

theorem checked_accept (W : Projection K (q^d-1) (remaining n q))
    (ht : ∃ u : ZMod (remaining n q), IsUnit u ∧ ∀ z ∈ Ω, log z = u*W.log (α+z)) :
    (checked P Ω α recover zs log x y).1.isSome = true := by
  have hv := (BinaryTwo.VerifyCost.verify_eq P Ω α hn hK id log zs hc).trans
    (P.verify_relative hrec hα hn hK W id log ht zs hc)
  simp only [checked,hv,if_true,Option.isSome_some]

end Ordinary

section Scale

/-- The inverse of the chosen denominator is computed a single time. -/
def scale (α : K) (zs : List K) : K := (α+zs.head?.getD 0)⁻¹

/-- Store each shifted label together with its scaled position. -/
def entries (δ : K) (zs : List K) (log : K → ZMod L) : List (K × ZMod L) :=
  let b := log (zs.head?.getD 0)
  zs.map fun z => (z*δ,log z-b)

def scaled (δ : K) (zs : List K) (log : K → ZMod L) : List K :=
  (entries δ zs log).map Prod.fst

omit [DecidableEq K] in
theorem scaled_eq (δ : K) (zs : List K) (log : K → ZMod L) :
    scaled δ zs log = zs.map (·*δ) := by rw [scaled,entries,List.map_map]; rfl

def lookup (rows : List (K × ZMod L)) (y : K) : ZMod L := (rows.lookup y).getD 0

private theorem lookup_map (hδ : δ ≠ 0) (v : K → ZMod L) {z : K} (hz : z ∈ zs) :
    lookup (zs.map fun t => (t*δ,v t)) (z*δ) = v z := by
  unfold lookup
  induction zs with
  | nil => contradiction
  | cons t ts ih =>
    by_cases he : z=t
    · subst t; simp
    have hne : z*δ ≠ t*δ := fun h => he (mul_right_cancel₀ hδ h)
    simpa only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr hne,cond_false]
      using ih ((List.mem_cons.mp hz).resolve_left he)

theorem entry_eq (hδ : δ ≠ 0) (log : K → ZMod L) {z : K} (hz : z ∈ zs) :
    lookup (entries δ zs log) (z*δ) = log z-log (zs.head?.getD 0) :=
  lookup_map hδ (fun t => log t-log (zs.head?.getD 0)) hz

/-- Reindexing the observed values leaves the polynomial factors
unchanged. No field automorphism is required. -/
def decoder (δ : K) (recover : (K → K) → ℕ) (R : K → K) : ℕ :=
  recover (fun z => R (z*δ))

theorem decoder_spec (hrec : Normalize.RecoverSpec Ω α⁻¹ N recover)
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) (hδ : δ ≠ 0) (log : K → ZMod L) :
    Normalize.RecoverSpec (scaled δ zs log).toFinset (α*δ)⁻¹ N (decoder δ recover) := by
  intro k hk u hu R hR
  apply hrec k hk u hu
  intro z hz
  have hm : z*δ ∈ (scaled δ zs log).toFinset := by
    rw [scaled_eq,List.mem_toFinset]
    exact List.mem_map.mpr ⟨z,(hzs z).mpr hz,rfl⟩
  have he : (α*δ)⁻¹*(z*δ) = α⁻¹*z := by
    rw [mul_inv,show α⁻¹*δ⁻¹*(z*δ) = α⁻¹*z*(δ⁻¹*δ) by ring,inv_mul_cancel₀ hδ,mul_one]
  rw [hR _ hm,he]

theorem scaled_ne (hn : ∀ z ∈ Ω, α+z ≠ 0) (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω)
    (hδ : δ ≠ 0) (log : K → ZMod L) :
    ∀ z ∈ (scaled δ zs log).toFinset, α*δ+z ≠ 0 := by
  intro z hz
  rw [scaled_eq,List.mem_toFinset] at hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  rw [← add_mul]
  exact mul_ne_zero (hn _ ((hzs _).mp ht)) hδ

end Scale
section Ratios

variable (P : Square n a q d)

def ratios (α : K) (recover : (K → K) → ℕ) (zs : List K)
    (log : K → ZMod (remaining n q)) (x y : K) : Option Report × ℕ :=
  let δ := scale α zs
  let rows := entries δ zs log
  let ys := rows.map Prod.fst
  checked P ys.toFinset (α*δ) (decoder δ recover) ys (lookup rows) x y

/-- The counter covers powers and Bézout products. Outside this
counter the scaled positions take one multiplication per sample,
and the scaled base takes one inverse and one multiplication. -/
theorem ratios_cost (α : K) (recover : (K → K) → ℕ) (zs : List K)
    (log : K → ZMod (remaining n q)) (x y : K) (hn : 4 ≤ n)
    (hq : q ≤ 2^14*n^2) (hz : zs.length ≤ q) :
    (ratios P α recover zs log x y).2 ≤ 2^22*n^4 := by
  let δ := scale α zs
  let ys := scaled δ zs log
  have hlen : ys.length ≤ q := by rw [show ys = _ from scaled_eq δ zs log,List.length_map]; exact hz
  exact checked_cost P ys.toFinset _ _ ys _ x y hn hq hlen (fun _ => List.mem_toFinset.mp)

variable (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
  (hn : ∀ z ∈ Ω, α+z ≠ 0) (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω)
  (log : K → ZMod (remaining n q))

include P hrec hzs in
omit [DecidableEq K] in
theorem anchor : zs.head?.getD 0 ∈ Ω := by
  have h₁ := P.q_large
  have h₂ := Nat.le_self_pow P.N_pos.ne' q
  exact ShiftedCost.anchor_mem (by omega : 1 < q^d-1) hrec hzs

include P hrec hn hzs in
omit [DecidableEq K] in
theorem scale_ne : scale α zs ≠ 0 :=
  inv_ne_zero (hn _ (anchor P hrec hzs))

include P hrec hn hzs in
theorem centered (W : Projection K (q^d-1) (remaining n q))
    (ht : ∃ u b, IsUnit u ∧ ∀ z ∈ Ω, log z = u*W.log (α+z)+b) :
    ∃ u, IsUnit u ∧ ∀ y ∈ (scaled (scale α zs) zs log).toFinset,
      lookup (entries (scale α zs) zs log) y = u*W.log (α*scale α zs+y) := by
  obtain ⟨u,b,hu,h⟩ := ht
  refine ⟨u,hu,?_⟩
  intro y hy
  rw [scaled_eq,List.mem_toFinset] at hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have hz₀ := anchor P hrec hzs
  have hz' := (hzs z).mp hz
  rw [entry_eq (scale_ne P hrec hn hzs) log hz,h z hz',h _ hz₀,
    add_sub_add_right_eq_sub,← mul_sub,Shifted.ratio_log W (hn z hz') (hn _ hz₀),
    ← add_mul,scale,div_eq_mul_inv]

variable [Fintype K] (hK : Fintype.card K=q^d) (x y : K)
include hrec hα hn hzs hK

theorem ratios_sound (hx : x^(2^n-1)=1) (hy : y^(2^n-1)=1) (r : Report)
    (hr : (ratios P α recover zs log x y).1=some r) :
    Report.Valid x y r := by
  have hd := scale_ne P hrec hn hzs
  exact checked_sound P (decoder_spec hrec hzs hd log) (mul_ne_zero hα hd)
    (scaled_ne hn hzs hd log) hK (fun _ => List.mem_toFinset.mp)
    (lookup (entries _ zs log)) x y hx hy r hr

theorem ratios_accept (W : Projection K (q^d-1) (remaining n q))
    (ht : ∃ u b, IsUnit u ∧ ∀ z ∈ Ω, log z = u*W.log (α+z)+b) :
    (ratios P α recover zs log x y).1.isSome=true := by
  have hd := scale_ne P hrec hn hzs
  exact checked_accept P (decoder_spec hrec hzs hd log) (mul_ne_zero hα hd)
    (scaled_ne hn hzs hd log) hK (fun _ => List.mem_toFinset.mp)
    (lookup (entries _ zs log)) x y W (centered P hrec hn hzs log W ht)

end Ratios
section Samples

variable [AddCommGroup E] [Field F] [DecidableEq F]
  (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)

/-- Secant report with a projected scalar table indexed by the original
sample coordinates. Only the two ordinary target decodings are needed. -/
def report (_sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (A c : K) (e : F →+* K) (idx : F ≃ Fin (s*s))
    (log : K → ZMod (remaining n (s*s))) (x y : K) : Option Report × ℕ :=
  let zs := points e idx A c
  ratios P D.alpha (BinaryTwo.Fast.direct d s zs D.alpha⁻¹) zs log x y

variable (hA : A^(s*s)=A) (hc : c^(s*s)=c) (e : F →+* K) (idx : F ≃ Fin (s*s))
  (log : K → ZMod (remaining n (s*s)))

/-- The same exponentiation and Bézout budget as for an absolute table. -/
theorem report_cost (A c x y : K) (hn : 4 ≤ n) (hq : s*s ≤ 2^14*n^2) :
    (report sz P D A c e idx log x y).2 ≤ 2^22*n^4 :=
  ratios_cost P D.alpha (BinaryTwo.Fast.direct d s (points e idx A c) D.alpha⁻¹) _ log x y hn hq (points_length e idx A c)

variable [Fintype K] [CharP K 2] (hK : Fintype.card K=(s*s)^d)
  [Field G] [Fintype G] (hG : Fintype.card G=2^n)
  (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hA hc hK

theorem accepted (x y : K)
    (W : Projection K ((s*s)^d-1) (remaining n (s*s)))
    (ht : ∃ u b, IsUnit u ∧ ∀ z ∈ positions (s*s) (units e idx) A c,
      log z = u*W.log (D.alpha+z)+b) :
    (report sz P D A c e idx log x y).1.isSome=true :=
  ratios_accept P ((BinaryTwo.decoder sz).spec P D hA hc e idx) (Samples.alpha_ne D P.q_pos)
    (shift_ne D (units_spec e idx) A c) (points_iff e idx A c) log hK x y W ht

include hG hx hy

/-- Even an arbitrary candidate scalar table can only be rejected or
give a valid order, least logarithm and nonmembership certificate. -/
theorem sound (r : Report)
    (hr : (report sz P D A c e idx log (f x) (f y)).1=some r) :
    Report.Valid x y r := by
  have hp (z : G) (hz : z ≠ 0) : f z ^ (2^n-1) = 1 := by
    rw [← hG,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hz,map_one]
  exact Report.Valid.of_map f
    (ratios_sound P ((BinaryTwo.decoder sz).spec P D hA hc e idx) (Samples.alpha_ne D P.q_pos)
      (shift_ne D (units_spec e idx) A c) (points_iff e idx A c) log hK _ _ (hp x hx) (hp y hy) r hr)

theorem complete
    (W : Projection K ((s*s)^d-1) (remaining n (s*s)))
    (ht : ∃ u b, IsUnit u ∧ ∀ z ∈ positions (s*s) (units e idx) A c,
      log z = u*W.log (D.alpha+z)+b) :
    ∃ r, (report sz P D A c e idx log (f x) (f y)).1=some r ∧ Report.Valid x y r := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp
    (accepted sz P D hA hc e idx log hK (f x) (f y) W ht)
  exact ⟨r,hr,sound sz P D hA hc e idx log hK hG f x y hx hy r hr⟩

end Samples
end BinarySecant.RatioReport
