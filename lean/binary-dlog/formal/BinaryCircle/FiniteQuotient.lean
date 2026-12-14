import BinaryCircle.NuTrace
import BinaryLog.Search

/-!
# Computing the quotient coefficient in the small field

Both coordinate traces at the marked point are defined, since the
Lang point is outside the rational cyclic kernel. Substitution into
the ordinary equation gives the square of the new coefficient.
It is enough to try the q base-field values.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHecke.PairedSum BinaryLog

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq K]
  {A C : k} {q d n : ℕ} {D : Elliptic.Data q d (Point K A C) K}

namespace FiniteQuotient

def coefficient (D : Elliptic.Data q d (Point K A C) K) : K :=
  let z := cosetSum x d D.Q D.P
  let w := cosetSum y d D.Q D.P
  w^2 + z*w - (z^3 + algebraMap k K A*z^2)

def target (enc : k ≃ Fin q) (D : Elliptic.Data q d (Point K A C) K) : k :=
  let b := coefficient D
  ((Search.elements enc).find? (fun c => decide ((algebraMap k K c)^2=b))).getD 1

theorem target_of_square [Fintype k] [CharP K 2]
    (enc : k ≃ Fin q) (D : Elliptic.Data q d (Point K A C) K)
    {c : k} (h : (algebraMap k K c)^2=coefficient D) : target enc D = c := by
  let test := fun t : k => decide ((algebraMap k K t)^2=coefficient D)
  obtain ⟨w,hw,hpass⟩ := Search.first_valid enc test ⟨c,decide_eq_true h⟩
  have he : (algebraMap k K w)^2=(algebraMap k K c)^2 := (of_decide_eq_true hpass).trans h.symm
  unfold test at hw
  dsimp only [target]
  rw [hw,Option.getD_some]
  exact (algebraMap k K).injective ((frobenius K 2).injective he)

end FiniteQuotient

namespace Nu.Extension
open FiniteQuotient

variable [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Fintype k] [DecidableEq L] [CharP L 2] (S : Extension L D n)

omit [CharP L 2] in
theorem marked_nonzero : S.R.Z.A ≠ 0 := by
  intro h
  have hu := S.R.Z.divides_order
  rw [h,addOrderOf_zero,Nat.dvd_one] at hu
  have := D.large
  omega

theorem coefficient_eq (he : d=2*n) :
    (algebraMap k K S.R.C₁)^2=coefficient D := by
  apply (algebraMap K L).injective
  have hp := affine S.R.Z.A S.marked_nonzero
  obtain ⟨hr,ht⟩ := S.marked_coordinates he
  rw [Kloosterman.eqn,hr,ht] at hp
  simp only [coefficient,map_pow,map_sub,map_add,map_mul,IsScalarTower.algebraMap_apply k K L] at hp ⊢
  linear_combination -hp

theorem target_eq [CharP K 2] (enc : k ≃ Fin q) (he : d=2*n) :
    target enc D = S.R.C₁ :=
  target_of_square enc D (S.coefficient_eq he)

include S in
theorem target_ne [CharP K 2] (enc : k ≃ Fin q) (he : d=2*n) :
    target enc D ≠ 0 := by rw [S.target_eq enc he]; exact S.R.ne

end Nu.Extension
end BinaryCircle
