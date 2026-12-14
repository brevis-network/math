import BlackDefs

/-!
# The modulus of a Frobenius orbit

A cyclic shift fixes the product after squaring its coefficients.
Every binary polynomial vanishing at the initial point also vanishes on
the whole orbit. The first return therefore certifies minimal degree.
-/

namespace BlackDLP

open Polynomial

variable {K : Type} [Field K] [CharP K 2] {g : K} {d : ℕ}

private theorem shift_product {M : Type} [CommMonoid M] (f : ℕ → M) (h : f d = f 0) :
    (∏ i ∈ Finset.range d, f (i + 1)) = ∏ i ∈ Finset.range d, f i := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.prod_range_succ (fun i => f (i + 1)), Finset.prod_range_succ' f, h]

private theorem modulus_fixed (o : Orbit g d) :
    (modulus g d).map (frobenius K 2) = modulus g d := by
  have hs (i : ℕ) : frobenius K 2 (orb g i) = orb g (i + 1) := by
    rw [frobenius_def, orb, orb, pow_succ (2 : ℕ), pow_mul]
  unfold modulus
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hs]
  apply shift_product (fun i => X + C (orb g i))
  rw [o.back]
  simp [orb]

theorem modulus_spec (o : Orbit g d) :
    Binary (modulus g d) ∧ (modulus g d).Monic ∧
    (modulus g d).natDegree = d ∧ (modulus g d).eval g = 0 := by
  refine ⟨?_, monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _), ?_, ?_⟩
  · intro i
    apply eq_zero_or_one_of_sq_eq_self
    rw [← frobenius_def, ← coeff_map, modulus_fixed o]
  · rw [modulus, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp
  · rw [modulus, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr o.pos)
    simp [orb, CharTwo.add_self_eq_zero]

private theorem distinct_conjugates (o : Orbit g d) {i j : ℕ}
    (hij : i < j) (hj : j < d) : orb g i ≠ orb g j := by
  intro he
  apply o.first (j - i) (by omega) (by omega)
  apply (iterateFrobenius K 2 i).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, orb, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel hij.le]
  exact he.symm

private theorem orbit_degree (o : Orbit g d) (ι : ZMod 2 →+* K)
    (q : (ZMod 2)[X]) (hn : q ≠ 0) (h : (q.map ι).eval g = 0) :
    d ≤ q.natDegree := by
  classical
  have hi : Set.InjOn (orb g) ↑(Finset.range d) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (distinct_conjugates o hlt (Finset.mem_range.mp hj) he).elim
    · exact heq
    · exact (distinct_conjugates o hgt (Finset.mem_range.mp hi) he.symm).elim
  have hm : (Finset.range d).image (orb g) ⊆ (q.map ι).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (Polynomial.map_ne_zero hn)).mpr
    change (q.map ι).eval (iterateFrobenius K 2 i g) = 0
    have hmap : (q.map ι).map (iterateFrobenius K 2 i) = q.map ι := by
      rw [map_map, RingHom.ext_zmod ((iterateFrobenius K 2 i).comp ι) ι]
    have he := Polynomial.eval_map_apply (p := q.map ι) (iterateFrobenius K 2 i) g
    rwa [hmap, h, map_zero] at he
  have hc := Finset.card_le_card hm
  rw [Finset.card_image_of_injOn hi, Finset.card_range] at hc
  exact hc.trans ((Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree q))

theorem irreducible_of_map (o : Orbit g d) (p : (ZMod 2)[X])
    {ι : ZMod 2 →+* K} (hp : p.map ι = modulus g d) : Irreducible p := by
  let _ : Algebra (ZMod 2) K := ι.toAlgebra
  obtain ⟨_, hm, hd, hr⟩ := modulus_spec o
  rw [← hp, monic_map_iff] at hm
  rw [← hp, natDegree_map] at hd
  have he : aeval g p = 0 := by
    rw [aeval_def]
    change p.eval₂ ι g = 0
    rw [← eval_map, hp, hr]
  have hmin : p = minpoly (ZMod 2) g := by
    apply minpoly.unique (ZMod 2) g hm he
    intro q hq hqe
    rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hq.ne_zero, hd]
    apply WithBot.coe_le_coe.mpr
    apply orbit_degree o ι q hq.ne_zero
    rw [eval_map]
    exact hqe
  rw [hmin]
  exact minpoly.irreducible (show IsIntegral (ZMod 2) g from ⟨p, hm, he⟩)

end BlackDLP
