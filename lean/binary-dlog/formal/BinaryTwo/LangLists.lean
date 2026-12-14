import BinaryTwo.RootLists
import BinaryHecke.CurveSearch

/-!
# Lang point selection with executable coefficient operations

The sparse polynomial has a linear-size coefficient list in q. Each
candidate abscissa leads to a quadratic polynomial. The final check
uses the point group and coordinate-wise Frobenius.
-/

namespace BinaryTwo.LangLists

open BinaryHecke BinaryHecke.Model BinaryHecke.BinaryRoots
open BinaryTwo.Synthetic Polynomial

variable {k K : Type*} [Field k] [Field K] {d q m : ℕ}

def horizontal (q : ℕ) (a c : K) : List K :=
  Dense.add (Dense.add (Dense.add (Dense.mon (2*q+2) 1)
    (Dense.scale (a^2) (Dense.add (Dense.mon 2 1) (Dense.mon (2*q) 1))))
    (Dense.mon (q+1) a)) [c^2]

def vertical (A c z : K) : List K := [-(z^3 + A*z^2 + c^2),z,1]

theorem horizontal_eq (q : ℕ) (a c : K) :
    poly (horizontal q a c) = LangSearch.horizontal q a c := by
  simp only [horizontal,Dense.add_spec,Dense.mon_spec,Dense.scale_spec,poly,
    LangSearch.horizontal,map_one,one_mul,mul_zero,add_zero]

theorem vertical_eq (A c z : K) :
    poly (vertical A c z) = LangSearch.vertical A c z := by
  simp only [vertical,poly,LangSearch.vertical,map_one,map_neg,mul_zero,add_zero]
  ring

theorem horizontal_length (q : ℕ) (a c : K) : (horizontal q a c).length = 2*q+3 := by
  simp only [horizontal,Dense.add_length,Dense.scale,List.length_map,Dense.mon,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

variable [CharP k 2] [DecidableEq K] [Algebra k K] {A c : k}

/-- Extend a point to K using the affine constructor. -/
def embed (K : Type*) [Field K] [Algebra k K] [DecidableEq K] (hc : c ≠ 0) :
    Point k A c → Point K A c
  | .zero => 0
  | .some z w _ => Model.mk A hc (algebraMap k K z) (algebraMap k K w)

theorem embed_eq [DecidableEq k] (hc : c ≠ 0) (Q : Point k A c) :
    embed K hc Q = includePoint K A c Q := by
  cases Q with
  | zero => rfl
  | some z w h =>
    have hn : includePoint K A c (.some z w h) ≠ 0 :=
      fun he => WeierstrassCurve.Affine.Point.some_ne_zero h
        (include_injective (he.trans (map_zero _).symm))
    exact LangSearch.mk_point hc _ hn

def frob (q : ℕ) (hc : c ≠ 0) : Point K A c → Point K A c
  | .zero => 0
  | .some z w _ => Model.mk A hc (z^q) (w^q)

def candidates (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    List (Point K A c) :=
  let a := algebraMap k K A
  let v := algebraMap k K c
  (RootLists.roots b (horizontal q (x Q) v)).flatMap fun z =>
    (RootLists.roots b (vertical a v z)).map (Model.mk A hc z)

def solve (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    Option (Point K A c) :=
  (candidates b q hc Q).find? fun P => decide (frob q hc P = P + Q)

theorem candidates_eq (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    candidates b q hc Q = LangSearch.candidates b q hc Q := by
  simp only [candidates,LangSearch.candidates,RootLists.roots_eq,horizontal_eq,vertical_eq]

theorem length_le (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    (candidates b q hc Q).length ≤ (2*q+2)*2 := by
  rw [candidates_eq]
  exact (LangSearch.cost b q hc Q).1

variable [Fintype k]

theorem frob_eq (hk : Fintype.card k = q) (hc : c ≠ 0) (P : Point K A c) :
    frob q hc P = π K A c P := by
  subst q
  cases P with
  | zero => rfl
  | some z w h =>
    have hn : π K A c (.some z w h) ≠ 0 :=
      WeierstrassCurve.Affine.Point.some_ne_zero _
    exact LangSearch.mk_point hc _ hn

theorem solve_eq (b : Coordinates K m) (hk : Fintype.card k = q) (hc : c ≠ 0)
    (Q : Point K A c) : solve b q hc Q = LangSearch.solve b q hc Q := by
  simp only [solve,LangSearch.solve,candidates_eq,frob_eq hk]

theorem sound (b : Coordinates K m) (hk : Fintype.card k = q) (hc : c ≠ 0)
    (Q P : Point K A c) (he : solve b q hc Q = some P) : π K A c P = P + Q :=
  LangSearch.sound b q hc Q P ((solve_eq b hk hc Q).symm.trans he)

theorem solve_spec [CharP K 2] [Fintype K] (b : Coordinates K m) (hcard : Fintype.card K = 2^m)
    (hk : Fintype.card k = q) (hK : Fintype.card K = q^d) (hc : c ≠ 0)
    (hd : 2 < d) (Q : Point K A c) (hQ : addOrderOf Q = d) (hfix : π K A c Q = Q) :
    ∃ P : Point K A c, solve b q hc Q = some P ∧ π K A c P = P + Q := by
  rw [solve_eq b hk]
  exact LangSearch.solve_spec b hcard hk hK hc hd Q hQ hfix

end BinaryTwo.LangLists
