import BinarySecant.Reindex

/-!
# The quotient of the anti-rational group and sample coverage

The kernel of the rational cyclic quotient on the twist is exactly
the two-torsion. The two twists have the same order. Hence the image
is killed by half that order and lies among the doubles. Conversely,
if x lifts an anti-rational point then x+πx lies in the rational
kernel. This forces π²x=x, and x−πx lifts twice the given point.

The affine input to the decoder excludes horizontal coordinate zero.
It therefore misses the kernel and uses only active scalar entries.
-/

namespace BinaryCircle.Nu

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant

section Quotient

variable {E E' F : Type*} [AddCommGroup E] [AddCommGroup E'] [Field F]
  {q d : ℕ} {D : Elliptic.Data q d E F} (U : Elliptic.Quotient D E')

theorem twistMap_killed (x : T D.π) (hx : twistMap U x = 0) : 2 • x = 0 := by
  have hz : U.φ x.val = 0 := congrArg Subtype.val hx
  obtain ⟨j,hj⟩ := (U.kernel _).mp hz
  have hfix : D.π x.val = x.val := by rw [hj,map_nsmul,D.fixed]
  rw [two_nsmul,add_eq_zero_iff_eq_neg]
  exact Subtype.ext (hfix.symm.trans (anti _ x))

/-- In the even cyclic kernel the half-order multiple is the unique
nonzero point of order two. -/
theorem twistMap_zero_iff (hd : Even d) (thin : Representatives.Thin E)
    (x : T D.π) : twistMap U x = 0 ↔ 2 • x = 0 := by
  refine ⟨twistMap_killed U x,fun hx => ?_⟩
  by_cases hz : x.val = 0
  · exact Subtype.ext (show U.φ x.val = 0 by rw [hz,map_zero])
  obtain ⟨j,hj⟩ := hd
  have hp : 0 < j := by have := D.large; omega
  have hn : j • D.Q ≠ 0 := by
    intro he
    have h := addOrderOf_dvd_of_nsmul_eq_zero he
    rw [D.order] at h
    have := Nat.le_of_dvd hp h
    omega
  have h₂ : 2 • (j • D.Q) = 0 := by
    rw [← mul_nsmul,show j*2=addOrderOf D.Q by rw [D.order]; omega,addOrderOf_nsmul_eq_zero]
  have hh : x.val = j • D.Q := thin _ _ hz hn (congrArg Subtype.val hx) h₂
  exact Subtype.ext ((U.kernel _).mpr ⟨j,hh⟩)

/-- Doubles on the target always have anti-rational lifts. -/
theorem double_mem_twistMap (hs : Function.Surjective U.φ) (y : T U.π') :
    2 • y ∈ (twistMap U).range := by
  obtain ⟨x,hx⟩ := hs y.val
  have h : U.φ (D.π x) = -y.val := by rw [← U.comm,hx,anti]
  have hz : U.φ (D.π x + x) = 0 := by rw [map_add,h,hx,neg_add_cancel]
  obtain ⟨i,hi⟩ := (U.kernel _).mp hz
  have he : D.π (D.π x + x) = D.π x + x := by rw [hi,map_nsmul,D.fixed]
  rw [map_add,add_comm (D.π x) x] at he
  have hf := add_right_cancel he
  refine ⟨⟨x-D.π x,(mem_T _ _).mpr ?_⟩,Subtype.ext ?_⟩
  · rw [map_sub,hf,neg_sub]
  · change U.φ (x-D.π x) = 2 • y.val
    rw [map_sub,hx,h,sub_neg_eq_add,two_nsmul]

end Quotient

namespace Extension

variable {k K L : Type} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Fintype k] [DecidableEq K] [DecidableEq L] [CharP L 2]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n)

theorem twist_kernel (hd : Even d) (x : T S.R.D.π) :
    twistMap S.R.Z x = 0 ↔ 2 • x = 0 :=
  twistMap_zero_iff S.R.Z hd
    (Representatives.thin_of_embedding (AddMonoidHom.id (Point L A C)) Function.injective_id) x

theorem psi_kernel (hd : Even d) (x : D.twist) : S.ψ x = 0 ↔ 2 • x = 0 := by
  change twistMap S.R.Z (S.sourceT x) = 0 ↔ _
  rw [S.twist_kernel hd,← map_nsmul,map_eq_zero_iff _ S.sourceT_injective]

omit [CharP L 2] in
/-- The nonzero horizontal coordinates used by the solver cannot
come from a point fixed by negation. -/
theorem psi_ne [CharP K 2] (x : D.twist) (hx : D.x x.val ≠ 0) : S.ψ x ≠ 0 := by
  intro he
  have h := twistMap_killed S.R.Z (S.sourceT x) he
  rw [← map_nsmul,map_eq_zero_iff _ S.sourceT_injective,two_nsmul,
    add_eq_zero_iff_eq_neg] at h
  have hf : -x.val = x.val := congrArg Subtype.val h.symm
  have hy := y_neg x.val
  rw [hf] at hy
  rw [S.coord] at hx
  exact hx (add_eq_left.mp hy.symm)

variable [DecidableEq k] [CharP k 2] [IsAlgClosed L]

/-- The twists have equal size by the two complementary point counts. -/
theorem twist_sizes (hc : C ≠ 0) (hk : Fintype.card k = q) :
    Nat.card (T S.R.D.π) = Nat.card S.Twist := by
  rw [S.R.source_frob]
  have hs := point_count (K:=L) A hc
  have he : Nat.card (G (π L A C)) = Kloosterman.count A C := by
    let f : G (π L A C) ≃ {P : Point L A C // π L A C P = P} :=
      Equiv.subtypeEquivRight (fun z => mem_G _ z)
    exact (Nat.card_congr f).trans (card_fixed A hc)
  rw [ker_card,he,hk] at hs
  rw [S.twist_order hc hk,← hs,Nat.add_sub_cancel]

theorem twist_double (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hd : Even d) {z : S.Twist} (H : Window z) (x : T S.R.D.π) :
    twistMap S.R.Z x ∈ Doubles S.Twist := by
  apply H.mem_iff_half_card.mpr
  rw [← map_nsmul,S.twist_kernel hd,← mul_nsmul,
    show Nat.card S.Twist / 2 * 2 = Nat.card (T S.R.D.π) by
      rw [S.twist_sizes hc hk]
      have := H.size
      omega]
  exact card_nsmul_eq_zero'

theorem twist_range (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hd : Even d) {z : S.Twist} (H : Window z) :
    (twistMap S.R.Z).range = Doubles S.Twist := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact S.twist_double hc hk hd H x
  · intro hy
    obtain ⟨x,rfl⟩ := mem_doubles.mp hy
    exact double_mem_twistMap S.R.Z S.onto x

theorem psi_range [Fintype K] (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hK : Fintype.card K = q^d) (he : d = 2*n) {z : S.Twist} (H : Window z) :
    S.ψ.range = Doubles S.Twist := by
  rw [← S.twist_range hc hk (he.symm ▸ even_two_mul n) H]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨S.sourceT x,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨t,rfl⟩ := S.sourceT_surjective hk hK he x
    exact ⟨t,rfl⟩

theorem psi_covered [CharP K 2] (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hd : Even d) {z : S.Twist} (H : Window z) :
    Sample.Covered D S.ψ index := by
  intro x hx
  exact H.mem_index.mpr ⟨S.psi_ne x hx.2,S.twist_double hc hk hd H (S.sourceT x)⟩

variable {J : Type} [Field J] [CharP J 2] [CharP K 2]
  [Algebra k J] [Algebra J L] [IsScalarTower k J L] [Fintype J] [DecidableEq J]
  (P : Square n a q d) (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
  {s : ℕ} (sz : BinaryTwo.Size d s) (hq : q = s*s)
  (hm : Kloosterman.count A C = BinarySecant.Parameters.order d q)

include sz hq hm in
theorem geometric_covered :
    Sample.Covered D (S.geometricPlan P base enc ι hι hc).map index :=
  S.psi_covered hc ((Fintype.card_congr base).trans (Fintype.card_fin _)) P.N_even
    (S.geometric_window P base enc ι hι hc sz hq hm)

include sz hq hm in
/-- Only divisor sections and the active cross comparison remain. -/
theorem geometric_relations
    (hs : (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit)
    (hcross : ∀ v p w r,
      Single (S.geometricPlan P base enc ι hι hc).data v p →
      Single (S.geometricPlan P base enc ι hι hc).data w r →
      OddPairing.Cross (v ∘ index) (w ∘ index)) :
    Relations (S.geometricPlan P base enc ι hι hc) :=
  Relations.of_sections P hs (S.geometric_valid P base enc ι hι hc)
    (S.geometric_window P base enc ι hι hc sz hq hm)
    (S.geometric_covered P base enc ι hι hc sz hq hm) hcross

include S hι sz hq hm in
theorem computed_relations
    (hs : (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit)
    (hcross : ∀ v p w r,
      Single (S.geometricPlan P base enc ι hι hc).data v p →
      Single (S.geometricPlan P base enc ι hι hc).data w r →
      OddPairing.Cross (v ∘ index) (w ∘ index)) :
    Relations (FinitePlan.layout base enc ι D hc P).plan :=
  S.finite_relations P base enc ι hι hc
    (S.geometric_relations P base enc ι hι hc sz hq hm hs hcross)

end Extension
end BinaryCircle.Nu
