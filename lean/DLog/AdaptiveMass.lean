import DLog.DuplicationTail

/-!
# Normalized mass from a shortest point in each coefficient parity class

The midpoint between two points with equal coefficient parity is again a
point of the same translate. A shortest point of each class then bounds
the whole class by a Gaussian on the original, unshifted lattice.
-/

namespace DLog.AdaptiveMass

open Matrix Real Duplication
open Triangular (Mat V point)

variable {d : ℕ} {F : Mat d} {s : V d} {a : Tags d} {r t : ℝ} {δ : Minima d}
  {z y w : Triangular.Z d}

/-- Compare the larger endpoint with the midpoint in the translated
lattice. This does not require the smaller endpoint to minimize its class. -/
theorem gap_of_parity (hd : IsMinimum F s a r) (hz : z = y + (2 : ℕ) • w)
    (hy : distSq F s a y ≤ distSq F s a z) :
    point F w ⬝ᵥ point F w ≤ distSq F s a z - r := by
  have he : distSq F s a y + distSq F s a z =
      2 * (distSq F s a (y + w) + point F w ⬝ᵥ point F w) := by
    rw [hz, two_smul]
    simp only [distSq, point_add, add_dotProduct, dotProduct_add]
    ring
  linarith only [he, hy, hd.lower (y + w)]

/-- Every coefficient parity class has a shortest point. -/
theorem exists_parity_minimum (hF : F.det ≠ 0) (s : V d) (a : Tags d)
    (p : Fin d → ZMod 2) :
    ∃ y, ShiftShell.parity y = p ∧
      ∀ z, ShiftShell.parity z = p → distSq F s a y ≤ distSq F s a z := by
  let v : Triangular.Z d := fun i => (p i).val
  have hv : ShiftShell.parity v = p := by
    funext i
    simp [ShiftShell.parity, v]
  let B := distSq F s a v
  have hs : {z | distSq F s a z ≤ B ∧ ShiftShell.parity z = p}.Finite :=
    (finite_sublevel hF s a B).subset (fun _ hz => hz.1)
  have hm (z : Triangular.Z d) :
      z ∈ hs.toFinset ↔ distSq F s a z ≤ B ∧ ShiftShell.parity z = p :=
    Set.Finite.mem_toFinset _
  obtain ⟨y, hy, hl⟩ := Finset.exists_min_image hs.toFinset (distSq F s a)
    ⟨v, (hm v).mpr ⟨le_rfl, hv⟩⟩
  refine ⟨y, ((hm y).mp hy).2, fun z hz => ?_⟩
  rcases le_total (distSq F s a z) B with h | h
  · exact hl z ((hm z).mpr ⟨h, hz⟩)
  · exact ((hm y).mp hy).1.trans h

/-- Encode a point by its parity and the half-difference from the chosen
minimum in that class. The second component has lattice squared length
at most the excess of the original squared distance. -/
theorem parity_embedding (hF : F.det ≠ 0) (hd : IsMinimum F s a r) :
    ∃ e : Triangular.Z d ↪ (Fin d → ZMod 2) × Triangular.Z d,
      ∀ z, (e z).1 = ShiftShell.parity z ∧
        point F (e z).2 ⬝ᵥ point F (e z).2 ≤ distSq F s a z - r := by
  choose v hv hmin using exists_parity_minimum hF s a
  have hex (z : Triangular.Z d) :
      ∃ w : Triangular.Z d, z = v (ShiftShell.parity z) + (2 : ℕ) • w := by
    obtain ⟨u, hu, _⟩ := ShiftShell.midpoint 0 0 (z := z) (hv (ShiftShell.parity z)).symm
    refine ⟨u - v (ShiftShell.parity z), ?_⟩
    rw [two_smul]
    exact (eq_sub_iff_add_eq.mpr hu).trans (by abel)
  choose w hw using hex
  let encode := fun z => (ShiftShell.parity z, w z)
  have hinj : Function.Injective encode :=
    Function.LeftInverse.injective (g := fun p => v p.1 + (2 : ℕ) • p.2)
      (fun z => (hw z).symm)
  exact ⟨⟨encode, hinj⟩, fun z => ⟨rfl, gap_of_parity hd (hw z) (hmin _ z rfl)⟩⟩

/-- At any positive reference scale, a single unshifted Gaussian controls
each parity class at every larger scale. -/
theorem mass_le_at {u : ℝ} (hF : F.det ≠ 0) (hd : IsMinimum F s a (δ s a))
    (hu : 0 < u) (ht : u ≤ t) :
    M F t δ s a ≤ 2 ^ d * (∑' w : Triangular.Z d,
      exp (-π * u * (point F w ⬝ᵥ point F w))) := by
  obtain ⟨e, he⟩ := parity_embedding hF hd
  let g (w : Triangular.Z d) := exp (-π * u * (point F w ⬝ᵥ point F w))
  have hg : Summable g := by
    simpa only [g, add_zero] using mass_summable hF hu 0
  let G (p : (Fin d → ZMod 2) × Triangular.Z d) := g p.2
  have hG : Summable G :=
    (summable_prod_of_nonneg (f := G) (fun _ => (exp_pos _).le)).mpr
      ⟨fun _ => hg, (hasSum_fintype _).summable⟩
  calc
    M F t δ s a ≤ ∑' p, G p := by
      rw [DuplicationTail.M_eq_tsum]
      refine Summable.tsum_le_tsum_of_inj e e.injective (fun _ _ => (exp_pos _).le) ?_
        (DuplicationTail.summable_weight hF (hu.trans_le ht) δ s a) hG
      intro z
      unfold DuplicationTail.weight G g
      rw [exp_le_exp, mul_assoc, mul_assoc]
      have hw : 0 ≤ point F (e z).2 ⬝ᵥ point F (e z).2 :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      exact mul_le_mul_of_nonpos_left (mul_le_mul ht (he z).2 hw (hu.le.trans ht))
        (neg_nonpos.mpr pi_pos.le)
    _ = _ := by
      rw [hG.tsum_prod, tsum_fintype]
      simp only [G, g, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Uniform bound independent of the shift, its denominator and the tag. -/
theorem mass_le (hF : F.det ≠ 0) (hd : IsMinimum F s a (δ s a)) (ht : 1 ≤ t) :
    M F t δ s a ≤ 2 ^ d * (∑' w : Triangular.Z d,
      exp (-π * (point F w ⬝ᵥ point F w))) := by
  simpa only [mul_one] using mass_le_at hF hd zero_lt_one ht

end DLog.AdaptiveMass
