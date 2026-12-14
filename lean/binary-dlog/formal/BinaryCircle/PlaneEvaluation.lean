import BinaryCircle.PlaneJets

/-!
# Fiber descriptions of both determinant arrows

The first arrow is identified by evaluating its two columns at the
generic point, where a nonzero map in the pencil either has full rank
or has one of the two prescribed quotient lines as image. The second
arrow is identified with the subspace of sections satisfying the two
flag conditions. Neither criterion takes a determinant multiplicity
as an input.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix PowerSeries Plane

variable {Γ K L : Type*} [Field K] [Field L]

/-- The generic matrix attached to a linear combination of the
two basis maps. -/
def pencil (ρ : K →+* L) (J : Fin 2 → M L) (x : V K) : M L :=
  (ρ (x 0)) • J 0 + (ρ (x 1)) • J 1

/-- The images of the singular elements of the pencil. The two
attainment statements are allowed to describe the same map. -/
structure Generic (A : Γ → M (PowerSeries K)) (p : Γ × Γ)
    (ρ : K →+* L) (J : Fin 2 → M L) (ι : Γ → V L) where
  eval : Γ → V K →ₛₗ[ρ] V L
  eval_inj : ∀ t, Function.Injective (eval t)
  columns : ∀ t j, eval t ((fiber (A t)).col j) = (J j).adjugate *ᵥ ι t
  independent : ∀ a b, ρ a • J 0 + ρ b • J 1 = 0 → a = 0 ∧ b = 0
  nonzero : ∀ t, ι t ≠ 0
  separated : Function.Injective (fun t => Submodule.span L {ι t})
  classification : ∀ x, x ≠ 0 → (pencil ρ J x).det = 0 →
    (pencil ρ J x).mulVecLin.range = Submodule.span L {ι p.1} ∨
    (pencil ρ J x).mulVecLin.range = Submodule.span L {ι p.2}
  first : ∃ x, x ≠ 0 ∧ (pencil ρ J x).mulVecLin.range = Submodule.span L {ι p.1}
  second : ∃ x, x ≠ 0 ∧ (pencil ρ J x).mulVecLin.range = Submodule.span L {ι p.2}

namespace Generic

variable {A : Γ → M (PowerSeries K)} {p : Γ × Γ} {ρ : K →+* L}
  {J : Fin 2 → M L} {ι : Γ → V L} (H : Generic A p ρ J ι)

include H in
theorem faithful (x : V K) (hx : x ≠ 0) : pencil ρ J x ≠ 0 := by
  intro h
  obtain ⟨h₀,h₁⟩ := H.independent _ _ h
  exact hx (by funext j; fin_cases j <;> assumption)

theorem apply (t : Γ) (x : V K) :
    H.eval t (fiber (A t) *ᵥ x) = (pencil ρ J x).adjugate *ᵥ ι t := by
  have he : fiber (A t) *ᵥ x =
      x 0 • (fiber (A t)).col 0 + x 1 • (fiber (A t)).col 1 := by
    funext i
    simp [mulVec,dotProduct,Fin.sum_univ_two,col,mul_comm]
  rw [he,map_add,LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ,H.columns,H.columns,
    pencil,adjugate_linear,add_mulVec,smul_mulVec,smul_mulVec]

include H in
theorem first_arrow : First A p (pencil ρ J) ι := by
  refine ⟨H.faithful,H.nonzero,?_,?_⟩
  · intro t w
    rw [← H.apply,← map_zero (H.eval t), (H.eval_inj t).eq_iff]
  · intro t
    constructor
    · rintro ⟨x,hx,hd,he⟩
      rcases H.classification x hx hd with h|h
      · exact Or.inl (H.separated (he.symm.trans h))
      · exact Or.inr (H.separated (he.symm.trans h))
    · intro ht
      have h : ∃ x, x ≠ 0 ∧ (pencil ρ J x).mulVecLin.range = Submodule.span L {ι t} := by
        rcases ht with rfl|rfl
        · exact H.first
        · exact H.second
      obtain ⟨x,hx,he⟩ := h
      have ha := (adjugate_kills_iff (H.nonzero t) _).mpr he.le
      exact ⟨x,hx,(rank_one_image (H.nonzero t) (H.faithful x hx)).mp ha⟩

end Generic

/-- Reduction at the parameter point. -/
def reduceVec (v : V (PowerSeries K)) : V K := fun i => constantCoeff (v i)

namespace Frames

variable {q : ℕ} {u v : K × K} {x y : SeriesPair K}
  {A B : M (PowerSeries K)} (H : Frames q u v x y A B)

/-- Sections whose evaluations lie on the two flags. -/
def flagged : Submodule K (V K) :=
  ⨅ i, (Submodule.span K {reduceVec (H.flags i)}).comap (fiber (H.eval i)).mulVecLin

theorem second_value (w : V K) (i : Fin 2) :
    (fiber B *ᵥ w) i = wedge (fiber (H.eval i) *ᵥ w) (reduceVec (H.flags i)) := by
  have he := congrArg (PowerSeries.constantCoeff (R := K))
    (H.second i (fun j => PowerSeries.C (w j)))
  simpa [fiber,wedge,reduceVec,mulVec,dotProduct,Fin.sum_univ_two] using he

/-- The kernel of the second specialized matrix is the flagged section
space. Both evaluation maps may individually be singular. -/
theorem second_kernel (hμ : ∀ i, reduceVec (H.flags i) ≠ 0) :
    (fiber B).mulVecLin.ker = H.flagged := by
  ext w
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff,flagged,Submodule.mem_iInf]
  apply forall_congr'
  intro i
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, Matrix.mulVecLin_apply,
    H.second_value]
  change wedge _ _ = 0 ↔ _
  have hs (a b : V K) : wedge a b = -wedge b a := by unfold wedge; ring
  rw [hs,neg_eq_zero,wedge_zero (hμ i)]
  exact exists_congr (fun _ => eq_comm)

theorem nullity_eq (hμ : ∀ i, reduceVec (H.flags i) ≠ 0) :
    nullity (fiber B) = Module.finrank K H.flagged := by
  rw [nullity,H.second_kernel hμ]

end Frames

section Assemble

open Boundary

variable {T X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]
  {D : Data T Γ X I R} {W : Semistable T Γ} {q : ℕ} {U : Covers Γ K}
  {v w : K × K} {m m' : Γ → ℕ}

/-- Construct a plane realization using the two geometric evaluation
descriptions. The two degree conditions are global geometric inputs. -/
def Realization.of_evaluations [CharP K 2] {ρ : K →+* L} {J : Fin 2 → M L} {ι : Γ → V L}
    {x y : Γ → SeriesPair K} {A B : Γ → M (PowerSeries K)}
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (frames : ∀ t, Frames q v w (x t) (y t) (A t) (B t))
    (hA : DegreeTwo A) (hB : DegreeTwo B)
    (src : W.Profile D m) (H : Generic A (W.labels D) ρ J ι)
    (hμ : ∀ t i, reduceVec ((frames t).flags i) ≠ 0)
    (hm : ∀ t, Module.finrank K (frames t).flagged = m' t) :
    Realization U (plane q v w) m m' :=
  of_frames hx hy frames hA hB H.first_arrow (profile_support src)
    (fun t => ((frames t).nullity_eq (hμ t)).trans (hm t))

end Assemble

end BinaryCircle.PlaneSection
