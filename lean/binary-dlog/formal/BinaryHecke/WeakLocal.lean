import BinaryHecke.WeakArtin
import BinaryHecke.BridgeCurve

/-!
# Local symbols suffice for the ray input

Use the image of the geometric subgroup with quadratic constants in
the odd abelian quotient, in additive notation, in place of an
abstract divisor group. A point is represented by its Frobenius class
and the class of a principal divisor by the negative of the local
symbols. This construction only requires a reciprocity identity for
the horizontal test functions. It does not prove class field theory.
-/

noncomputable section

namespace BinaryHecke.Weak.Local

open GaloisBound Residues Model

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Image of the subgroup with quadratic constants. -/
abbrev Image (π : G →* Q) := ↥(π.ker.map (project π))

variable {π : G →* Q} {z : G}

/-- The image of the kernel is commutative, even though the ambient
quotient retains the action of the deck transformations. -/
instance imageCommGroup (π : G →* Q) : CommGroup (Image π) where
  mul_comm := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨u,hu,rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Subgroup.mem_map.mp hy
    apply Subtype.ext
    change project π u * project π v = project π v * project π u
    rw [← map_mul,← map_mul,project_eq,mul_inv_rev,← mul_assoc]
    exact subset_closure (Subgroup.subset_closure (Or.inl ⟨u,v,hu,hv,rfl⟩))

/-- Additive notation for the group of classes used by the bridge. -/
abbrev Div (π : G →* Q) := Additive (Image π)

private def lift (v : Image π) := Classical.choose (Subgroup.mem_map.mp v.property)

private theorem lift_kernel (v : Image π) : π (lift v) = 1 :=
  (Classical.choose_spec (Subgroup.mem_map.mp v.property)).1

private theorem lift_spec (v : Image π) : project π (lift v) = v.val :=
  (Classical.choose_spec (Subgroup.mem_map.mp v.property)).2

variable {E K : Type*} [AddCommGroup E] [Field K] {q d k : ℕ} {D : Elliptic.Data q d E K}

/-- Four local symbols combined into one homomorphism. The translation
law is naturality of local reciprocity, with the wrapped residues
transported by the square of Frobenius. The last condition is the
product formula on x+x(U), including the double pole at infinity. -/
structure Symbols (D : Elliptic.Data q d E K) (π : G →* Q) (z : G) where
  deck : G
  frob : D.twist → G
  points_kernel : ∀ x, π ((frob x)^2) = 1
  symbol : Four Kˣ →* Image π
  inertia : ∃ v, project π z = (symbol v).val
  translate : ∀ v w : Four Kˣ,
    w.1^(q^2) = v.2.1 → w.2.1 = v.1 → w.2.2.1 = v.2.2.2^(q^2) → w.2.2.2 = v.2.2.1 →
    (symbol w).val = (project π deck)⁻¹ * (symbol v).val * project π deck
  product : ∀ x : D.twist, x ≠ 0 → ∀ v : Four Kˣ,
    forget v = four D (fun Z => D.x Z + D.x x.val) →
    (symbol v).val⁻¹ = project π ((frob x)^2) * project π ((frob (-x))^2) /
      project π ((frob 0)^2)^2

namespace Symbols

variable (H : Symbols D π z) {Fun : Type*} [CommGroup Fun]

def pt (x : D.twist) : Div π :=
  Additive.ofMul ⟨project π ((H.frob x)^2),Subgroup.mem_map.mpr
    ⟨(H.frob x)^2,H.points_kernel x,rfl⟩⟩

def div (r : Fun →* Four Kˣ) (f : Fun) : Div π := Additive.ofMul (H.symbol (r f))⁻¹

theorem div_mul (r : Fun →* Four Kˣ) (f g : Fun) :
    H.div r (f*g) = H.div r f + H.div r g := by
  rw [div,div,div,map_mul,map_mul,mul_inv,ofMul_mul]

variable {a c : K} {W : Anti.Ordinary D a c} {r : Fun →* Four Kˣ} {pull : Fun → Fun}

private theorem transfer (V : Evaluation W r pull) (f : Fun) :
    lift (Additive.toMul (H.div r (pull f))) *
      (H.deck⁻¹ * lift (Additive.toMul (H.div r f)) * H.deck)⁻¹ ∈ killed π 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := V.translated f
  rw [← project_eq,map_mul,map_mul,map_inv,lift_spec,lift_spec]
  change (H.symbol (r (pull f))).val⁻¹ =
    (project π H.deck)⁻¹ * (H.symbol (r f)).val⁻¹ * project π H.deck
  rw [H.translate _ _ h₀ h₁ h₂ h₃,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

/-- Recovery of the full Artin input from the local geometry. -/
def reciprocity (V : Evaluation W r pull) :
    Reciprocity π z r pull (H.div r) H.pt where
  deck := H.deck
  frob := H.frob
  art t := lift (Additive.toMul t)
  symbol v := lift (H.symbol v)
  div_mul := H.div_mul r
  kernel _ := lift_kernel _
  local_kernel _ := lift_kernel _
  points_kernel := H.points_kernel
  product x y := by rw [← project_eq,map_mul,lift_spec,lift_spec,lift_spec,toMul_add]; rfl
  principal f := by
    rw [← project_one,map_mul,lift_spec,lift_spec]
    exact inv_mul_cancel _
  inertia := by
    obtain ⟨v,hv⟩ := H.inertia
    exact ⟨v,by rw [← project_eq,lift_spec,hv]⟩
  translate := H.transfer V
  points x := by rw [← project_eq,lift_spec]; rfl

variable [CharP K 2]

/-- Recover the divisor equality that the bridge uses, now as an
identity in the group of classes. -/
theorem horizontal (V : Evaluation W r pull) (hq : q=2^k) :
    Bridge.Horizontal V (H.div r) H.pt := by
  intro x hx
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have hz := D.fixed_anti hn x.property
  have hdeg : (Polynomial.X + Polynomial.C (D.x x.val)).degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (show 1 < d from lt_trans (by decide) D.large)
  have hdeg₀ : (0 : Polynomial K).degree < d := by simp
  obtain ⟨h₁,h₂⟩ := Evaluation.fixed_linear hq hz
  have hr : Regular (four D (affine W (Polynomial.X + Polynomial.C (D.x x.val)) 0)) := by
    simpa [affine,four] using Evaluation.linear_regular (D:=D) hq hz
  have he := V.poly_res _ _ hdeg hdeg₀ h₁ h₂ hr
  apply Additive.toMul.injective
  rw [toMul_sub,toMul_add,toMul_nsmul]
  apply Subtype.ext
  exact H.product x hx _ (by simpa [affine,four] using he)

/-- All additional divisor and evaluation data for a given V, with
the original deck and point lifts unchanged. -/
theorem exists_data (V : Evaluation W r pull) (hq : q=2^k) :
    ∃ (div : Fun → Div π) (pt : D.twist → Div π) (C : Reciprocity π z r pull div pt),
      C.deck=H.deck ∧ C.frob=H.frob ∧ Bridge.Horizontal V div pt :=
  ⟨H.div r,H.pt,H.reciprocity V,rfl,rfl,H.horizontal V hq⟩

end Symbols

end BinaryHecke.Weak.Local
