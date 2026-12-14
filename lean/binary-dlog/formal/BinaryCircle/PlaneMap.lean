import BinaryCircle.Plane
import BinaryCircle.BoundaryProjective

/-!
# Circle multiplicity as a projective kernel count

The determinant calculation counts rational directions on the source.
A pair of linear maps may be substituted as soon as its composite has
the same zero directions as the evaluation functional.
-/

namespace BinaryCircle.Plane

variable {q : ℕ} {F K : Type*} [Field F] [Field K] [CharP K 2] [DecidableEq K]
  {u v : K × K} {ι : F →+* K}

/-- The rational linear equation associated to the flag direction. -/
def lineMap (F : Type*) [Field F] [Algebra F K] (u v : K × K) (x : Option K) :
    F × F →ₗ[F] K where
  toFun p := p.1 • line x u + p.2 • line x v
  map_add' p r := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a p := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,mul_smul,RingHom.id_apply]

omit [CharP K 2] [DecidableEq K] in
theorem lineMap_vec [Algebra F K] (u v : K × K) (x : Option K) (a : Option F) :
    lineMap F u v x (vec a) = line x (combine (algebraMap F K) u v a) := by
  cases a with
  | none => simp [lineMap,vec,Rank.vec,combine]
  | some a =>
    rw [line_combine]
    simp [lineMap,vec,Rank.vec,Algebra.smul_def]

variable [Fintype F] [Fintype K]

theorem counts_of_test (hp : ∃ n : ℕ, q = 2^n) (hF : Fintype.card F = q)
    (hK : Fintype.card K = q^2) (hn : ∀ a, combine ι u v a ≠ 0)
    (x : Option K) {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq V]
    (g : F × F →ₗ[F] V) (he : ∀ a, g (vec a) = 0 ↔ line x (combine ι u v a) = 0) :
    (plane q u v).mult q x = Boundary.lines g := by
  rw [counts hp hF hK hn,Boundary.lines_eq,parameters]
  apply congrArg Finset.card
  exact Finset.filter_congr (fun a _ => (direction_iff (hn a) x).trans (he a).symm)

theorem counts_kernel [Algebra F K] (hp : ∃ n : ℕ, q = 2^n)
    (hF : Fintype.card F = q) (hK : Fintype.card K = q^2)
    (hn : ∀ a, combine (algebraMap F K) u v a ≠ 0) (x : Option K) :
    (plane q u v).mult q x = Boundary.lines (lineMap F u v x) :=
  counts_of_test hp hF hK hn x _ (fun a => by rw [lineMap_vec])

theorem counts_comp (hp : ∃ n : ℕ, q = 2^n) (hF : Fintype.card F = q)
    (hK : Fintype.card K = q^2) (hn : ∀ a, combine ι u v a ≠ 0)
    (x : Option K) {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [DecidableEq W]
    (f : F × F →ₗ[F] V) (g : V →ₗ[F] W)
    (he : ∀ a, g (f (vec a)) = 0 ↔ line x (combine ι u v a) = 0) :
    (plane q u v).mult q x = Boundary.lines (g.comp f) :=
  counts_of_test hp hF hK hn x _ he

end BinaryCircle.Plane
