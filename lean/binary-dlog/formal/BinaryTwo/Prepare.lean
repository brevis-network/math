import BinaryTwo.LangLists

/-!
# Executable assembly of the ordinary curve data

The point constructor, coordinate powers and list operations provide
the data fields. Their compatibility with the Mathlib Frobenius and
the abstract interpolation interface is verified separately.
-/

namespace BinaryTwo.Prepare

open BinaryHecke BinaryHecke.Model BinaryHecke.CurveSearch
open BinaryHecke.BinaryRoots BinaryTwo.LangLists

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP k 2] [CharP K 2]
  [Fintype k] [DecidableEq k] [DecidableEq K] {A c : k} {m q d H : ℕ}

/-- The Frobenius endomorphism with explicit coordinate data. -/
def frobenius (hk : Fintype.card k = q) (hc : c ≠ 0) : Point K A c →+ Point K A c where
  toFun := frob q hc
  map_zero' := rfl
  map_add' := by
    intro P Q
    rw [frob_eq hk,frob_eq hk,frob_eq hk,map_add]

omit [CharP K 2] [DecidableEq k] in
theorem frobenius_eq (hk : Fintype.card k = q) (hc : c ≠ 0) :
    (frobenius hk hc : Point K A c →+ _) = π K A c :=
  AddMonoidHom.ext fun P => frob_eq hk hc P

private def data (hk : Fintype.card k = q) (hd : 2 < d) (hc : c ≠ 0)
    (Q P : Point K A c) (hQ : addOrderOf Q = d) (hfix : π K A c Q = Q)
    (hP : π K A c P = P + Q) : Elliptic.Data q d (Point K A c) K where
  π := frobenius hk hc
  x := x
  Q := Q
  P := P
  large := hd
  order := hQ
  fixed := by rw [frobenius_eq,hfix]
  lang := by rw [frobenius_eq,hP]
  frob_ne := by
    rw [frobenius_eq]
    exact (Model.data hk hd Q P hQ hfix hP).frob_ne
  coord := by
    rw [frobenius_eq]
    exact (Model.data hk hd Q P hQ hfix hP).coord
  neg := fun Z _ => x_neg Z
  pair := pair

private def assemble (hk : Fintype.card k = q) (hd : 2 < d)
    (b : Rational k d H) (P : Point K b.A b.c)
    (hP : π K b.A b.c P = P + embed K b.hc b.Q) : Prepared k K q d H := by
  let Q := embed K b.hc b.Q
  have ho : addOrderOf Q = d := by unfold Q; rw [embed_eq,include_order,b.order]
  have hfix : π K b.A b.c Q = Q := by unfold Q; rw [embed_eq,include_fixed]
  let D := data hk hd b.hc Q P ho hfix hP
  have hπ : D.π = π K b.A b.c := frobenius_eq hk b.hc
  let model : Anti.Ordinary D (algebraMap k K b.A) (algebraMap k K b.c) := {
    y := y
    coord := fun Z _ => by rw [hπ,y_frob,hk]
    neg := fun Z _ => y_neg Z
    affine := affine
    realize := fun z w _ h => realize b.hc z w h }
  refine ⟨b.A,b.c,b.hc,b.card,D,model,?_,?_,represents b.hc rfl,hπ,rfl⟩
  · rw [← map_pow,← hk,FiniteField.pow_card]
  · rw [← map_pow,← hk,FiniteField.pow_card]

/-- Search for the rational point and solve its Lang equation using the
list-based root algorithm. -/
def run (enc : k ≃ Fin q) (basis : Coordinates K m) (hd : 2 < d) (H : ℕ) :
    Option (Prepared k K q d H) :=
  let hk := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  (CurveSearch.select enc hd H).bind fun b =>
    let Z := embed K b.hc b.Q
    match h : LangLists.solve basis q b.hc Z with
    | none => none
    | some P => some (assemble hk hd b P (LangLists.sound basis hk b.hc Z P h))

theorem success [Fintype K] (enc : k ≃ Fin q) (basis : Coordinates K m) (hd : 2 < d)
    (hK : Fintype.card K = q^d) (hcard : Fintype.card K = 2^m)
    (hex : ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = H ∧
      ∃ Z : Point k A c, addOrderOf Z = d) :
    ∃ B, run enc basis hd H = some B := by
  have hk := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  obtain ⟨b,hb⟩ := select_spec enc hd hex
  have ho : addOrderOf (embed K b.hc b.Q) = d := by rw [embed_eq,include_order,b.order]
  have hf : π K b.A b.c (embed K b.hc b.Q) = embed K b.hc b.Q := by
    rw [embed_eq,include_fixed]
  obtain ⟨P,hP,_⟩ := LangLists.solve_spec basis hcard hk hK b.hc hd _ ho hf
  simp only [run,hb,Option.bind_some]
  split
  · rename_i h
    rw [hP] at h
    contradiction
  · exact ⟨_,rfl⟩

end BinaryTwo.Prepare
