import BinaryHecke.Torsion
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Sylow

/-!
# A rational point of the prescribed order

For every prime power dividing d, Sylow's theorem supplies a subgroup
of order equal to the square of that prime power. The bound on torsion
forces the exponent to contain the prime power. This proves the result
without an assumption on the invariant factors of an elliptic curve.
-/

namespace BinaryHecke.Model

universe u
variable {d : ℕ}

private theorem exponent_divisible {G : Type u} [AddCommGroup G] [Finite G]
    (hbound : ∀ n : ℕ, 0 < n → ∀ {I : Type u} (f : I → G),
      Function.Injective f → (∀ i, n • f i = 0) → Nat.card I < 2*n^2)
    (h : d^2 ∣ Nat.card G) : d ∣ AddMonoid.exponent G := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp hd
  cases i with
  | zero => simp
  | succ i =>
    have hcard : p^((i+1)*2) ∣ Nat.card (Multiplicative G) := by
      rw [pow_mul,Nat.card_congr Multiplicative.toAdd]
      exact (pow_dvd_pow_of_dvd hd 2).trans h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨S,hS⟩ := Sylow.exists_subgroup_card_pow_prime p hcard
    let f : S → G := fun z => Multiplicative.toAdd z.val
    have hinj : Function.Injective f :=
      Multiplicative.toAdd.injective.comp Subtype.val_injective
    by_contra hno
    have ht (z : S) : p^i • f z = 0 := by
      have ho : addOrderOf (f z) ∣ p^((i+1)*2) := by
        change orderOf (z.val : Multiplicative G) ∣ _
        rw [Subgroup.orderOf_coe,← hS]
        exact orderOf_dvd_natCard z
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp ho
      have hji : j ≤ i := by
        by_contra! hji
        apply hno
        exact (pow_dvd_pow p hji).trans (hj ▸ AddMonoid.addOrder_dvd_exponent (f z))
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero,hj]
      exact pow_dvd_pow p hji
    have hlt := hbound (p^i) (Nat.pow_pos hp.pos) f hinj ht
    rw [hS,pow_mul,pow_succ' p i,mul_pow] at hlt
    have hv : 2 ≤ p^2 := hp.two_le.trans (Nat.le_self_pow (by decide) p)
    exact hlt.not_ge (Nat.mul_le_mul_right _ hv)

variable {k K : Type*} [Field k] [Field K] [CharP k 2] [Fintype k] [DecidableEq k]
  {A C : k} {q : ℕ}

/-- Existence of an exact-order point on the ordinary binary model. -/
theorem point_of_order (hc : C ≠ 0) (hd : 0 < d)
    (h : d^2 ∣ Kloosterman.count A C) :
    ∃ Q : Point k A C, addOrderOf Q = d := by
  let G := Point k A C
  have hcard : Nat.card G = Kloosterman.count A C := card A hc
  have hp : 0 < Nat.card G := by rw [hcard,Kloosterman.count]; exact Nat.succ_pos _
  let : Finite G := (Nat.card_pos_iff.mp hp).2
  have he : d ∣ AddMonoid.exponent G :=
    exponent_divisible (fun _ hn _ f hf ht => Multiple.bound hc hn f hf ht) (hcard.symm ▸ h)
  have he' : 0 < AddMonoid.exponent G :=
    Nat.pos_of_dvd_of_pos AddGroup.exponent_dvd_nat_card hp
  obtain ⟨Q,hQ⟩ := AddMonoid.exists_addOrderOf_eq_exponent (AddMonoid.exponent_pos.mp he')
  have hpos : 0 < AddMonoid.exponent G / d := Nat.div_pos (Nat.le_of_dvd he' he) hd
  have hdiv : AddMonoid.exponent G / d ∣ addOrderOf Q := by
    rw [hQ]
    exact Nat.div_dvd_of_dvd he
  exact ⟨(AddMonoid.exponent G / d) • Q,
    (addOrderOf_nsmul_of_dvd hpos.ne' hdiv).trans (by rw [hQ,Nat.div_div_self he he'.ne'])⟩

variable [Algebra k K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- A point count divisible by d² suffices to construct the geometric
data for the reduction in the degree-d extension. -/
theorem data_of_count (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hK : Fintype.card K = q^d) (hd : 2 < d)
    (h : d^2 ∣ Kloosterman.count A C) :
    ∃ D : Elliptic.Data q d (Point K A C) K,
      D.π = π K A C ∧ D.x = x ∧
      Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K C)) := by
  obtain ⟨Q,hQ⟩ := point_of_order hc (by omega) h
  obtain ⟨D,_,hD⟩ := data_of_point hc hk hK hd Q hQ
  exact ⟨D,hD⟩

end BinaryHecke.Model
