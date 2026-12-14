import BinaryHecke.AntiLang
import BinaryHecke.QuotientCount
import BinaryHecke.PointOrder

/-!
# An ordinary cyclic quotient from the point count

The input is an ordinary binary model with nonzero C and a count divisible
by d squared, where d = 2n ≥ 5. This file assembles an actual order-d
point, a Lang point, both elliptic models and the explicit quotient.
It also proves equality of rational point counts and equality of the
anti-rational point counts over algebraic closures. The existence of an
initial model with the requested point count is an external input here.
-/

namespace BinaryHecke.CyclicModel

open BinaryHecke.Model BinaryHecke.Elliptic BinaryHecke.KernelOutside
  BinaryHecke.ParityKernel BinaryHecke.QuotientCoordinates

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  {A C : k} {q d n : ℕ}

/-- The common interface of the finite-field and geometric constructions. -/
structure Realization (K : Type*) [Field K] [Algebra k K] [DecidableEq K]
    (A C : k) (q d n : ℕ) where
  D : Data q d (Point K A C) K
  source_frob : D.π=π K A C
  source_x : D.x=x
  source_ordinary : Anti.Ordinary D (algebraMap k K A) (algebraMap k K C)
  C₁ : k
  ne : C₁ ≠ 0
  target_elliptic : (Model.curve A C₁).IsElliptic
  coefficient : algebraMap k K C₁ ^ 2=B₁ D.Q n
  Z : Quotient D (Point K A C₁)
  target_frob : Z.π'=π K A C₁
  coords : ∀ U, Outside D.Q U →
    Z.φ U ≠ 0 ∧ x (Z.φ U)=X D.Q n U ∧ y (Z.φ U)=Y D.Q n U

variable [CharP k 2] [CharP K 2] [DecidableEq k]

theorem finite [Fintype K] (hc : C ≠ 0) (hk : Fintype.card k=q)
    (hK : Fintype.card K=q^d) (hd : 5 ≤ d) (he : d=2*n) (hm : d^2 ∣ Kloosterman.count A C) :
    Nonempty (Realization K A C q d n) := by
  obtain ⟨Q,hQ⟩ := point_of_order hc (by omega) hm
  have ho : addOrderOf (includePoint K A C Q)=d := (include_order Q).trans hQ
  obtain ⟨P,hP⟩ := lang_exists hc hk hK _ (include_fixed Q) ho.dvd
  obtain ⟨c₁,hc₁,hE,hB,Z,hπ,hZ⟩ :=
    RationalQuotient.exists_quotient hk hd he _ P ho (include_fixed Q) hP
  exact ⟨Model.data hk (by omega) _ P ho (include_fixed Q) hP,rfl,rfl,
    Model.ordinary hk (by omega) _ P ho (include_fixed Q) hP hc,
    c₁,hc₁,hE,hB,Z,hπ,hZ⟩

variable [IsAlgClosed K]

theorem counts (hc : C ≠ 0) (R : Realization K A C q d n) (hs : Function.Surjective R.Z.φ) :
    Kloosterman.count A C = Kloosterman.count A R.C₁ ∧
    Nat.card {P : Point K A C // π K A C P= -P} =
      Nat.card {V : Point K A R.C₁ // π K A R.C₁ V= -V} := by
  have h₁ : Function.Surjective (R.D.π-AddMonoidHom.id (Point K A C)) := by
    rw [R.source_frob]
    exact lang_surjective A hc
  have h₂ : Function.Surjective (R.D.π+AddMonoidHom.id (Point K A C)) := by
    rw [R.source_frob]
    exact AntiLang.surjective A hc
  have h := QuotientCount.fixed R.Z hs h₁
  have h' := QuotientCount.anti R.Z hs h₂
  rw [R.source_frob,R.target_frob,card_fixed A hc,card_fixed A R.ne] at h
  rw [R.source_frob,R.target_frob] at h'
  exact ⟨h,h'⟩

theorem geometric (hc : C ≠ 0) (hk : Fintype.card k=q)
    (hd : 5 ≤ d) (he : d=2*n) (hm : d^2 ∣ Kloosterman.count A C) :
    ∃ R : Realization K A C q d n,
      Function.Surjective R.Z.φ ∧
      (∀ V, Nat.card {U : Point K A C // R.Z.φ U=V}=d) ∧
      Kloosterman.count A C = Kloosterman.count A R.C₁ ∧
      Nat.card {P : Point K A C // π K A C P= -P} =
        Nat.card {V : Point K A R.C₁ // π K A R.C₁ V= -V} := by
  obtain ⟨Q,hQ⟩ := point_of_order hc (by omega) hm
  have ho : addOrderOf (includePoint K A C Q)=d := (include_order Q).trans hQ
  obtain ⟨P,hP⟩ := lang_surjective A hc (includePoint K A C Q)
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_iff_eq_add'] at hP
  obtain ⟨c₁,hc₁,hE,hB,Z,hπ,hs,hfib,hZ⟩ :=
    QuotientFibres.geometric hk hd he _ P hc ho (include_fixed Q) hP
  let R : Realization K A C q d n :=
    ⟨Model.data hk (by omega) _ P ho (include_fixed Q) hP,rfl,rfl,
    Model.ordinary hk (by omega) _ P ho (include_fixed Q) hP hc,
    c₁,hc₁,hE,hB,Z,hπ,hZ⟩
  exact ⟨R,hs,hfib,counts hc R hs⟩

end BinaryHecke.CyclicModel
