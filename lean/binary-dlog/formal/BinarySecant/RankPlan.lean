import BinarySecant.ActiveRank
import BinarySecant.Coverage
import BinarySecant.Engine

/-!
# Dimensions and generator counts for the finite layout

The matrix includes the copies of the projected outputs. Their number
is half the twist order minus one, and their indexing has no duplicate
labels. The primitive outputs form a set of size φ(L), independently
of the size of the kernel supported on the auxiliary coordinates.
-/

namespace BinarySecant.Projected

open BinaryHecke BinaryKummer.Presentation

variable {T Γ X I J : Type*} {L : ℕ} [NeZero L] [AddCommGroup T] [AddCommGroup Γ]
    [Fintype T] [Fintype X] [Fintype J] [DecidableEq T] [DecidableEq X] [DecidableEq J]
    {D : BinaryCircle.Data T Γ X I (ZMod L)} {j : J → T} {u : J → ZMod L}

/-- The number of primitive projected outputs is Euler's totient of
the retained modulus. -/
theorem Generated.generator_count (H : Generated D j u) :
    Nat.card {v : (output D j).range // Primitive v.val} = L.totient := by
  let f (a : (ZMod L)ˣ) : (output D j).range :=
    ⟨a.val • u,(output D j).range.smul_mem _ H.projection⟩
  let g : (ZMod L)ˣ → {v : (output D j).range // Primitive v.val} :=
    fun a => ⟨f a,(H.generators (f a)).mpr ⟨a,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      obtain ⟨w,hw⟩ := OddPairing.primitive_certificate H.primitive
      have he : a.val • u = b.val • u := congrArg
        (fun v : {v : (output D j).range // Primitive v.val} => v.val.val) h
      have hh := congrArg (fun v => w ⬝ᵥ v) he
      simp only [dotProduct_smul,hw,smul_eq_mul,mul_one] at hh
      exact Units.ext hh
    · intro v
      obtain ⟨a,ha⟩ := (H.generators v.val).mp v.property
      exact ⟨a,Subtype.ext (Subtype.ext ha.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg),Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

end BinarySecant.Projected

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant BinarySecant.Projected

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP K 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n s : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n) (P : Square n a q d)
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
  [IsAlgClosed L]

include S hι in
theorem layout_cards :
    let B := FinitePlan.layout base enc ι D hc P
    let m := Kloosterman.count A C
    Fintype.card B.T = 2*q+2-m ∧ Fintype.card B.Γ = m*(2*q+2-m) := by
  rw [FinitePlan.layout,S.coefficient_selected P base,FinitePlan.layoutAt_eq]
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  let e := S.frame P base enc ι hι hc
  have ht := S.twist_order hc hk
  have hg : Nat.card S.Quadratic = Kloosterman.count A C * (2*q+2-Kloosterman.count A C) := by
    exact S.size.trans (congrArg₂ Nat.mul (S.quotient_order hc) ht)
  exact ⟨Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr e.α.toEquiv).trans ht),
    Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr e.β.toEquiv).trans hg)⟩

include S hι in
theorem layout_dimensions (sz : BinaryTwo.Size d s) (hq : q = s*s)
    (hm : Kloosterman.count A C = BinarySecant.Parameters.order d q) :
    let B := FinitePlan.layout base enc ι D hc P
    let m := BinarySecant.Parameters.order d q
    let t := 2*q+2-m
    let r := t/2-1
    (activeList B.plan.scalar).length = r ∧
    Fintype.card (BinarySecant.Projected.Cols B.T (Option J) (Active B.T)) = q^2+1+t+r ∧
    Fintype.card (BinarySecant.Projected.Rows B.T B.Γ (Fin (q+1)) (Active B.T)) = t+m*t+t*(q+1)^2+r := by
  let B := FinitePlan.layout base enc ι D hc P
  obtain ⟨ht,hg⟩ := S.layout_cards P base enc ι hι hc
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hw := S.finite_window P base enc ι hι hc sz hq hm
  have hj := activeList_card (FinitePlan.covers base enc ι D hc P).scalar
  have he := hw.card_active
  rw [Nat.card_eq_fintype_card (α:=B.T),ht,hm] at he
  rw [hm] at ht hg
  refine ⟨hj.trans he,?_⟩
  have h := dimensions (T:=B.T) (Γ:=B.Γ) (I:=Fin (q+1)) (X:=Option J) (J:=Active B.T)
  rw [Nat.card_eq_fintype_card] at he
  rw [Fintype.card_option,hJ,ht,hg,he,Fintype.card_fin] at h
  exact h

end BinaryCircle.Nu.Extension

namespace BinarySecant.Prepared

open BinaryCircle BinaryHecke BinaryHermite BinaryKummer.Presentation
open Square (remaining)

variable {k K J : Type} [Field k] [Field K] [Field J]
    [CharP k 2] [CharP K 2] [CharP J 2] [Algebra k K] [Algebra k J] [Algebra J K]
    [IsScalarTower k J K] [Fintype k] [Fintype J]
    [DecidableEq k] [DecidableEq J] [DecidableEq K]
    {d s a n : ℕ} (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (base : k ≃ Fin (s*s)) (enc : J ≃ Fin ((s*s)^2))
    (B : Bundle k K s d)

include sz in
/-- All dimensions follow from the order test on the prepared model. -/
theorem dimensions (hd : 4 < d) :
    let A := FinitePlan.layout base enc (algebraMap J K) B.D B.hc P
    let m := Parameters.order d (s*s)
    let t := 2*(s*s)+2-m
    let r := t/2-1
    (activeList A.plan.scalar).length = r ∧
    Fintype.card (Projected.Cols A.T (Option J) (Active A.T)) = (s*s)^2+1+t+r ∧
    Fintype.card (Projected.Rows A.T A.Γ (Fin (s*s+1)) (Active A.T)) =
      t+m*t+t*(s*s+1)^2+r := by
  classical
  let L := AlgebraicClosure K
  have he (z) : algebraMap K L (algebraMap J K z) = algebraMap J L z :=
    (IsScalarTower.algebraMap_apply J K L z).symm
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  obtain ⟨S⟩ := Nu.extend_model (L:=L) B.D B.hc hk hd P.N_eq B.frob B.coord
  exact S.layout_dimensions P base enc (algebraMap J K) he B.hc sz rfl B.card

variable [Fintype K] (hK : Fintype.card K=(s*s)^d) (hd : 4 < d)
    (hL : 1 < remaining n (s*s))
include sz hd hK hL

/-- For a prepared curve the actual projected elimination returns a
basis. No auxiliary geometric presentation or curve existence criterion
is required at this stage. -/
theorem rank :
    let C := (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P).plan
    Projected.Generated C.data index
      (Projected.solve C.data index C.scalar C.quadratic C.projective C.pair
        (activeList C.scalar)) :=
  (relations sz P base enc B hK hd hL).active_rank
    (FinitePlan.covers base enc (algebraMap J K) B.D B.hc P) sz P B.model
    (Family.units_spec (algebraMap k K) base) hK B.hA B.hC B.hmk (algebraMap J K) enc

/-- Exact projection size, number of generators, and total solution count. -/
theorem solution_counts :
    let C := (FinitePlan.layout base enc (algebraMap J K) B.D B.hc P).plan
    let A := Projected.output C.data index
    let m := remaining n (s*s)
    Nat.card A.range = m ∧ Nat.card {v : A.range // Primitive v.val} = m.totient ∧
      Nat.card (Projected.solutions C.data index) = m * Nat.card A.ker := by
  let _ : NeZero (remaining n (s*s)) := ⟨P.remaining_pos.ne'⟩
  have H := rank sz P base enc B hK hd hL
  exact ⟨H.card,H.generator_count,H.total⟩

end BinarySecant.Prepared
