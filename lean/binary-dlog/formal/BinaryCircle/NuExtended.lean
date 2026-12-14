import BinaryCircle.NuDescent
import BinaryCircle.NuFinite

/-!
# Embedding the finite input into the geometric construction

The finite ambient field J need not contain a fourth extension of the
base field. Its Lang point and translation are extended to an algebraic
closure L before the quotient and divisor weights are formed. The source
twist and all horizontal evaluations retain their original J coordinates.
-/

namespace BinaryCircle.Nu

open BinaryHecke BinaryHecke.Model BinaryHecke.CyclicModel

variable {k J L : Type*} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k} {q d n : ℕ}

variable (L) (D₀ : Elliptic.Data q d (Point J A C) J)

noncomputable def extendSource : D₀.twist →+ Point L A C :=
  (Model.extend J L A C).comp D₀.twist.subtype

variable {L}

omit [Fintype k] in
theorem extendSource_injective : Function.Injective (extendSource L D₀) :=
  Model.extend_injective.comp Subtype.val_injective

theorem extendSource_anti (hπ : D₀.π=π J A C) (x : D₀.twist) :
    π L A C (extendSource L D₀ x) = -extendSource L D₀ x := by
  have h := (D₀.mem_twist x.val).mp x.property
  rw [hπ] at h
  rw [extendSource,AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,
    extend_comm,h,map_neg]

omit [Fintype k] in
theorem extend_x (P : Point J A C) :
    x (Model.extend J L A C P)=algebraMap J L (x P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some _ _ _ => rfl

/-- Compatibility data tying the finite search result to the geometric
quotient constructed over the larger scalar field. -/
structure Extension (L : Type*) [Field L] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
    [DecidableEq L] (D₀ : Elliptic.Data q d (Point J A C) J) (n : ℕ) where
  R : Realization L A C q d n
  Q : R.D.Q=Model.extend J L A C D₀.Q
  P : R.D.P=Model.extend J L A C D₀.P
  onto : Function.Surjective R.Z.φ
  fibre : ∀ V, Nat.card {U : Point L A C // R.Z.φ U=V}=d
  frob : D₀.π=π J A C
  coord : D₀.x=x

variable [CharP k 2] [CharP L 2] [IsAlgClosed L]

theorem extend_model (hc : C ≠ 0) (hk : Fintype.card k=q) (hd : 5 ≤ d) (he : d=2*n)
    (hπ : D₀.π=π J A C) (hx : D₀.x=x) : Nonempty (Extension L D₀ n) := by
  let Q := Model.extend J L A C D₀.Q
  let P := Model.extend J L A C D₀.P
  have hQ : addOrderOf Q=d := (addOrderOf_injective _ Model.extend_injective D₀.Q).trans D₀.order
  have hf : π L A C Q=Q := by unfold Q; rw [extend_comm,← hπ,D₀.fixed]
  have hp : π L A C P=P+Q := by
    unfold P Q
    rw [extend_comm,← hπ,D₀.lang,map_add]
  obtain ⟨c₁,hc₁,hE,hB,Z,hπ',hs,hfib,hZ⟩ :=
    QuotientFibres.geometric hk hd he Q P hc hQ hf hp
  let R : Realization L A C q d n :=
    ⟨Model.data hk (by omega) Q P hQ hf hp,rfl,rfl,
    Model.ordinary hk (by omega) Q P hQ hf hp hc,c₁,hc₁,hE,hB,Z,hπ',hZ⟩
  exact ⟨R,rfl,rfl,hs,hfib,hπ,hx⟩

namespace Extension

variable {D₀} (S : Extension L D₀ n)

omit [CharP k 2] [CharP L 2] [IsAlgClosed L] in
theorem anti_source (U : D₀.twist) :
    S.R.D.π (extendSource L D₀ U)= -extendSource L D₀ U := by
  rw [S.R.source_frob,extendSource_anti D₀ S.frob]

omit [CharP k 2] [CharP L 2] [IsAlgClosed L] in
theorem horizontal (U : D₀.twist) :
    S.R.D.alpha + S.R.D.x (extendSource L D₀ U) =
      algebraMap J L (D₀.alpha+D₀.x U.val) := by
  rw [Elliptic.Data.alpha,Elliptic.Data.alpha,S.R.source_x,S.coord,S.P,
    extendSource,AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,extend_x,extend_x,map_add]

noncomputable def sourceT : D₀.twist →+ T S.R.D.π where
  toFun U := ⟨extendSource L D₀ U,(mem_T _ _).mpr (S.anti_source U)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

noncomputable def ψ : D₀.twist →+ T S.R.Z.π' := (twistMap S.R.Z).comp S.sourceT

theorem trace_onto : Function.Surjective (tr S.R.Z.π') := by
  rw [S.R.target_frob]
  exact tr_surjective _ (lang_surjective A S.R.ne)

theorem norm_onto : Function.Surjective (norm S.R.Z.π') := by
  rw [S.R.target_frob]
  exact norm_surjective _ (AntiLang.surjective A S.R.ne)

variable {R X I : Type*} [CommRing R] [NeZero d] (u : Rˣ)
  (b : Bool → T S.R.Z.π') (label : Bool → Gamma S.R.Z.π' → X)
  (pair : T S.R.Z.π' → I → Gamma S.R.Z.π' × Gamma S.R.Z.π')
  (mult : Bool → T S.R.Z.π' → I → I → X → ℕ)
  (hu : u^d=1)

theorem lifted (hc : C ≠ 0) (x : D₀.twist) :
    ∃ t, ν S.R.Z S.onto ((descent S.R.Z S.onto u b label pair mult hu S.trace_onto).emb t)
      = extendSource L D₀ x ∧
      (circleData S.R.Z S.onto u b label pair mult).tr t= -S.ψ x ∧
      (circleData S.R.Z S.onto u b label pair mult).χ t=1 := by
  have h : Function.Surjective (S.R.D.π-AddMonoidHom.id (Point L A C)) := by
    rw [S.R.source_frob]
    exact lang_surjective A hc
  exact descent_lift S.R.Z S.onto u b label pair mult hu S.trace_onto h (S.sourceT x)

end Extension

end BinaryCircle.Nu
