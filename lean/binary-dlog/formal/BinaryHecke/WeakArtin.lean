import BinaryHecke.WeakModel
import BinaryHecke.WeakRec
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Ray reciprocity on a generating family

The coefficient-free inputs are the Artin product laws, local symbols
on residue units, and the principal and translation identities for
individual low-degree polynomials pulled back by powers of translation.
The two identities on all formal products follow by homomorphism
extension in a quotient of the Galois group.
-/

noncomputable section

namespace BinaryHecke.Weak.Model

open GaloisBound Residues

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem proTwo_conj {x : G} (hx : ProTwo x) (g : G) :
    ProTwo ((MulAut.conj g) x) := by
  intro U hU h1
  have hc : Continuous (MulAut.conj g : G → G) :=
    (continuous_const.mul continuous_id).mul continuous_const
  obtain ⟨n,hn⟩ := hx _ (hU.preimage hc) (by simpa using h1)
  exact ⟨n,by rw [← map_pow]; exact hn⟩

private theorem relations_normal (π : G →* Q) :
    (Subgroup.closure (relations π 1)).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply Subgroup.le_normalizer_closure_iff.mpr
  intro g _ x hx
  apply Subgroup.subset_closure
  change (MulAut.conj g) x ∈ relations π 1
  have hker (t : G) (ht : π t=1) : π ((MulAut.conj g) t) = 1 := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,ht,mul_one,mul_inv_cancel]
  rcases hx with ⟨a,b,ha,hb,rfl⟩|⟨a,rfl⟩|⟨hx,hpro⟩
  · exact Or.inl ⟨_,_,hker a ha,hker b hb,by simp only [map_mul,map_inv]⟩
  · exact Or.inr (Or.inl ⟨1,by simp⟩)
  · exact Or.inr (Or.inr ⟨hker x hx,proTwo_conj hpro g⟩)

/-- The closed relations that impose commutativity on the kernel
and discard pro-2 elements there. The distinguished tame inertia is
retained by taking its placeholder in `relations` to be 1. -/
def oddKernel (π : G →* Q) : Subgroup G :=
  (Subgroup.closure (relations π 1)).topologicalClosure

instance (π : G →* Q) : (oddKernel π).Normal := by
  have := relations_normal π
  exact Subgroup.is_normal_topologicalClosure _

def project (π : G →* Q) : G →* G ⧸ oddKernel π := QuotientGroup.mk' _

theorem project_eq (π : G →* Q) {g h : G} :
    project π g = project π h ↔ g*h⁻¹ ∈ killed π 1 := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  exact QuotientGroup.eq_one_iff _

theorem project_one (π : G →* Q) {g : G} :
    project π g = 1 ↔ g ∈ killed π 1 :=
  QuotientGroup.eq_one_iff _

variable {E K : Type*} [AddCommGroup E] [Field K] {a c : K}
  {q d : ℕ} {D : Elliptic.Data q d E K} {W : Anti.Ordinary D a c}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem generators_ext {f g : Functions W →* G}
    (h : ∀ u, f (atom u) = g (atom u)) : f=g := by
  apply MonoidHom.ext
  intro t
  change f (Multiplicative.ofAdd (Multiplicative.toAdd t)) =
    g (Multiplicative.ofAdd (Multiplicative.toAdd t))
  induction Multiplicative.toAdd t using FreeAbelianGroup.induction_on with
  | zero => rw [ofAdd_zero,map_one,map_one]
  | of u => exact h u
  | neg u ih => rw [ofAdd_neg,map_inv,map_inv,ih]
  | add x y hx hy => rw [ofAdd_add,map_mul,map_mul,hx,hy]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private def invert (f : Functions W →* G) : Functions W →* G where
  toFun t := (f t)⁻¹
  map_one' := by simp
  map_mul' x y := by rw [mul_comm,map_mul,mul_inv_rev]

variable {T Y : Type*} [AddCommGroup Y]

/-- Group-level class field theory only needs to give the principal
and deck formulas for individual generators. The other laws are
additivity of Artin symbols, realization of the chosen tame generator,
and the Frobenius classes over the rational points. -/
structure Artin (π : G →* Q) (z : G) (d₀ : Atom W → Y) (pt : T → Y) where
  deck : G
  frob : T → G
  art : Y → G
  symbol : Four Kˣ → G
  kernel : ∀ D, π (art D) = 1
  local_kernel : ∀ v, π (symbol v) = 1
  points_kernel : ∀ x, π ((frob x)^2) = 1
  product : ∀ D E, project π (art (D+E)) = project π (art D) * project π (art E)
  symbol_mul : ∀ v w, project π (symbol (v*w)) = project π (symbol v) * project π (symbol w)
  principal : ∀ u, project π (art (d₀ u)) = (project π (symbol (residue W (atom u))))⁻¹
  inertia : ∃ v, project π z = project π (symbol v)
  translate : ∀ u, project π (art (d₀ (shift u))) =
    project π (deck⁻¹ * art (d₀ u) * deck)
  points : ∀ x, project π (art (pt x)) = project π ((frob x)^2)

namespace Artin

variable {π : G →* Q} {z : G} {d₀ : Atom W → Y} {pt : T → Y}
    (C : Artin π z d₀ pt)

private def globalMap : Functions W →* G ⧸ oddKernel π where
  toFun t := project π (C.art (divisor d₀ t))
  map_one' := by
    have h := C.product (divisor d₀ 1) (divisor d₀ 1)
    rw [← divisor_mul,one_mul] at h
    exact mul_left_cancel ((mul_one _).trans h).symm
  map_mul' f g := by rw [divisor_mul,C.product]

private def localMap : Functions W →* G ⧸ oddKernel π where
  toFun t := project π (C.symbol (residue W t))
  map_one' := by
    rw [map_one]
    have h := C.symbol_mul 1 1
    rw [one_mul] at h
    exact mul_left_cancel ((mul_one _).trans h).symm
  map_mul' f g := by rw [map_mul,C.symbol_mul]

private theorem principal_all (t : Functions W) :
    C.art (divisor d₀ t) * C.symbol (residue W t) ∈ killed π 1 := by
  have h : C.globalMap = invert C.localMap := by
    apply generators_ext
    intro u
    change project π (C.art (divisor d₀ (atom u))) = (project π (C.symbol (residue W (atom u))))⁻¹
    rw [divisor_atom,C.principal]
  rw [← project_one,map_mul,← eq_inv_iff_mul_eq_one]
  exact DFunLike.congr_fun h t

private theorem translate_all (t : Functions W) :
    C.art (divisor d₀ (pull W t)) * (C.deck⁻¹*C.art (divisor d₀ t)*C.deck)⁻¹ ∈ killed π 1 := by
  let conj := (MulAut.conj (project π (C.deck⁻¹))).toMonoidHom
  have hc (x : G) : project π (C.deck⁻¹*x*C.deck) = conj (project π x) := by
    change _ = (MulAut.conj (project π (C.deck⁻¹))) (project π x)
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,inv_inv]
  have h : C.globalMap.comp (pull W) = conj.comp C.globalMap := by
    apply generators_ext
    intro u
    change project π (C.art (divisor d₀ (pull W (atom u)))) =
      conj (project π (C.art (divisor d₀ (atom u))))
    rw [pull_atom,divisor_atom,divisor_atom,C.translate,hc]
  rw [← project_eq,hc]
  exact DFunLike.congr_fun h t

/-- The complete input for `Evaluation.hrec_direct`. -/
def reciprocity : Reciprocity π z (residue W) (pull W) (divisor d₀) pt where
  deck := C.deck
  frob := C.frob
  art := C.art
  symbol := C.symbol
  div_mul := divisor_mul d₀
  kernel := C.kernel
  local_kernel := C.local_kernel
  points_kernel := C.points_kernel
  product D E := (project_eq π).mp (by rw [C.product,map_mul])
  principal := C.principal_all
  inertia := C.inertia.imp fun _ => (project_eq π).mp
  translate := C.translate_all
  points x := (project_eq π).mp (C.points x)

end Artin

end BinaryHecke.Weak.Model
