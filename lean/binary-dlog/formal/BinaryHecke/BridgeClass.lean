import BinaryHecke.Branches
import BinaryHecke.GaloisClass
import BinaryHecke.DihedralAction

/-!
# From the ray divisor class group to the geometric branch

Keep the ordinary discrete group of divisors separate from its image in
the completed odd abelian Galois quotient. The local symbols in the point
formula and the symbols used here are the same. Exactness at the subgroup
of principal classes is the combined input from the product formula,
the elliptic divisor class criterion and weak approximation.
-/

noncomputable section

namespace BinaryHecke.Bridge

open Parameters Cocycle GaloisBound Dihedral DihedralGroup Weak.Model
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K E : Type*} [Field K] [AddCommGroup E] {D : Elliptic.Data q N E K}
  {π : G →* DihedralGroup N} {z : G} {degree : G → ZMod p}
  {Div : Type*} [AddCommGroup Div] {J : Type} [AddCommGroup J]

/-- Classical data on the punctured cover over the quadratic constants.
Here Div is the discrete divisor group, J is the group of rational points
of the Jacobian, and `art` takes values in the completed Galois group.
The sign in the product formula is immaterial for the image equality. -/
structure RayClassData (R : Weak.Local.Symbols D π z) (degree : G → ZMod p)
    (Div : Type*) [AddCommGroup Div] (J : Type) [AddCommGroup J] where
  art : Div →+ Weak.Local.Div π
  cls : Div →+ ℤ × J
  point : J → Div
  point_cls : ∀ j, cls (point j) = (1,j)
  principal : ∀ u : Weak.Local.Div π,
    (∃ d, cls d = 0 ∧ art d = u) ↔ ∃ v, Additive.ofMul (R.symbol v) = u
  local_inertia : ∀ v, ∃ g, project π g = (R.symbol v).val ∧ g ∈ killed π z
  degree_continuous : IsLocallyConstant degree
  degree_add : ∀ g t, degree (g*t) = degree g + degree t
  degree_art : ∀ g d, π g = 1 → project π g = (Additive.toMul (art d)).val →
    degree g = ((cls d).1 : ZMod p)
  dense : ∀ t, π t = 1 → t ∈ closure {x | π x = 1 ∧ ∃ d,
    project π x = (Additive.toMul (art d)).val}

namespace RayClassData
/-- The principal subgroup equality used above follows from three
classical formulas. The function group in this lemma can be larger
than the subgroup used to evaluate the sparse test functions. -/
theorem principal_image (R : Weak.Local.Symbols D π z)
    {Fun : Type*} (div : Fun → Div) (r : Fun → Residues.Four Kˣ)
    (art : Div →+ Weak.Local.Div π) (cls : Div →+ ℤ × J)
    (hexact : ∀ d, cls d = 0 ↔ ∃ g, div g = d) (hw : Function.Surjective r)
    (hrec : ∀ g, art (div g) = -Additive.ofMul (R.symbol (r g)))
    (u : Weak.Local.Div π) :
    (∃ d, cls d = 0 ∧ art d = u) ↔ ∃ v, Additive.ofMul (R.symbol v) = u := by
  constructor
  · rintro ⟨d,hc,rfl⟩
    obtain ⟨g,rfl⟩ := (hexact d).mp hc
    exact ⟨(r g)⁻¹, by rw [hrec, map_inv, ofMul_inv]⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨g,hg⟩ := hw v⁻¹
    exact ⟨div g, (hexact _).mpr ⟨g,rfl⟩, by rw [hrec,hg,map_inv,ofMul_inv,neg_neg]⟩


variable {R : Weak.Local.Symbols D π z} (A : RayClassData R degree Div J)

/-- Representatives of the dense image of divisors. -/
def lift (d : Div) : G :=
  Classical.choose (Subgroup.mem_map.mp (Additive.toMul (A.art d)).property)

theorem lift_kernel (d : Div) : π (A.lift d) = 1 :=
  (Classical.choose_spec (Subgroup.mem_map.mp (Additive.toMul (A.art d)).property)).1

theorem lift_class (d : Div) :
    project π (A.lift d) = (Additive.toMul (A.art d)).val :=
  (Classical.choose_spec (Subgroup.mem_map.mp (Additive.toMul (A.art d)).property)).2

theorem lift_mul (d t : Div) :
    A.lift (d+t) * (A.lift d * A.lift t)⁻¹ ∈ killed π 1 := by
  rw [← project_eq, map_mul, A.lift_class, A.lift_class, A.lift_class, map_add, toMul_add]
  rfl

theorem lift_principal (d : Div) (hd : A.cls d = 0) : A.lift d ∈ killed π z := by
  obtain ⟨v,hv⟩ := (A.principal (A.art d)).mp ⟨d,hd,rfl⟩
  obtain ⟨g,hg,hz⟩ := A.local_inertia v
  have hx : project π (A.lift d) = project π g := by rw [A.lift_class,hg,← hv]; rfl
  let W := (Subgroup.closure (relations π z)).topologicalClosure
  have hy : A.lift d * g⁻¹ ∈ W := killed_one_le π z ((project_eq π).mp hx)
  have hh := W.mul_mem hy hz
  rwa [inv_mul_cancel_right] at hh

include A in
/-- The local realization of z and exactness recover both kernel
membership and zero degree. -/
theorem inertia (hk : IsClosed {g : G | π g = 1}) : π z = 1 ∧ degree z = 0 := by
  obtain ⟨v,hv⟩ := R.inertia
  obtain ⟨d,hd,he⟩ := (A.principal (Additive.ofMul (R.symbol v))).mpr ⟨v,rfl⟩
  have ha : project π z = (Additive.toMul (A.art d)).val := by rw [he]; exact hv
  have hz : π z = 1 := by
    have h := (project_eq π).mp (ha.trans (A.lift_class d).symm)
    have h₀ : π (z * (A.lift d)⁻¹) = 1 := killed_one_kernel hk h
    rwa [map_mul,map_inv,A.lift_kernel,inv_one,mul_one] at h₀
  exact ⟨hz,by rw [A.degree_art z d hz ha,hd]; simp⟩

theorem classLaw (hk : IsClosed {g : G | π g = 1}) : ClassLaw π z A.lift A.cls degree := by
  obtain ⟨hz,hd⟩ := A.inertia hk
  refine ⟨A.lift_kernel,A.lift_mul,classes_of_points A.cls A.point A.point_cls,
    A.lift_principal,hz,hd,A.degree_continuous,A.degree_add,
    fun d => A.degree_art _ _ (A.lift_kernel d) (A.lift_class d), ?_⟩
  intro t ht
  apply closure_mono _ (A.dense t ht)
  rintro x ⟨hx,d,hD⟩
  exact ⟨hx,d,(project_eq π).mp (hD.trans (A.lift_class d).symm)⟩

include A in
theorem artin (hk : IsClosed {g : G | π g = 1}) :
    ∃ rep : ℤ × J → G, GaloisBound.Artin π z degree rep :=
  (A.classLaw hk).artin

end RayClassData

variable [NeZero N] [CharP K 2] {E' : Type*} [AddCommGroup E'] [Fintype J]
  {τ : G →* Equiv.Perm (ZMod N)} {W : E} {f : G}

/-- All the geometry and deck equations expected by `of_spectrum`.
The three Frobenius tests are at the level point, the auxiliary Lang
point and the individual anti-rational lifts. -/
theorem ray_geometry (P : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (A : Cycle τ) (hc : IsLocallyConstant τ)
    (U : Elliptic.Quotient D E') (R : Weak.Local.Symbols D A.deck z)
    (C₀ : RayClassData R degree Div J) (hj : Fintype.card J ≤ (q+1)^2)
    (hf : FrobeniusAt D τ f D.P 2)
    (hW : (LangGeometry.twist D.π)^[2] W - W = D.Q)
    (hg : FrobeniusAt D τ R.deck W 2)
    (hpoint : ∀ x, FrobeniusAt D τ (R.frob x) x.val 1) :
    Geometry n (PadicCharacter.lift P he hd) A.deck D z degree R.deck R.frob ∧
      Function.Surjective A.deck ∧ A.deck f = r 2 ∧ A.deck R.deck = r 1 ∧
      ∀ x, A.deck (R.frob x) = sr 0 := by
  obtain ⟨_,hart⟩ := C₀.artin (A.kernel_closed hc)
  have hturn := A.lang_rotation hW hg
  have hpts (x : D.twist) := A.anti x.property (hpoint x)
  refine ⟨Geometry.ray hart hj R,A.onto (A.transitive hturn) (hpts 0),?_,hturn,hpts⟩
  simpa only [mul_one, Nat.cast_ofNat] using A.marked U
    (j := 1) (Z := D.P) (by rw [one_smul]; rfl) hf

end BinaryHecke.Bridge
