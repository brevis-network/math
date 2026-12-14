import BinaryTwo.FastDirect
import BinaryTwo.Square
import BinaryHermite.PointDecoder

/-! # The two-interpolation algorithm at the anti-rational points -/

namespace BinaryTwo
open BinaryHermite (PointDecoder Square)
open BinaryHecke BinaryKummer BinaryLog

variable {n a d s : ℕ} {K E J I G : Type*}
  [Field K] [CharP K 2] [DecidableEq K]
  [AddCommGroup E] [Field J] [Field I] [DecidableEq I]
  {A c : K} {mk : K → K → E}

/-- Each common-power recovery uses two ordinary affine solves. -/
def decoder (p : Size d s) : PointDecoder d (s*s) K where
  decode := Fast.direct d s
  correct := Fast.direct_correct p

/-- Read one logarithm or report nonmembership. The outer option
handles rejection of the point table. -/
def run (p : Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (A c : K) (mk : K → K → E)
    (e : I →+* K) (ι : J →+* K) (idx : I ≃ Fin (s*s)) (labels : J ≃ Fin ((s*s)^2))
    (log : E → ZMod (Square.remaining n (s*s))) (x y : K) :=
  (decoder p).run P D A c mk e ι idx labels log x y

variable [Fintype K] [Field G] [Fintype G]

/-- No correctness assumption on the input table is needed. -/
theorem run_iff (p : Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (e : I →+* K) (ι : J →+* K) (idx : I ≃ Fin (s*s)) (labels : J ≃ Fin ((s*s)^2))
    (log : E → ZMod (Square.remaining n (s*s))) (hK : Fintype.card K=(s*s)^d)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) :
    run p P D A c mk e ι idx labels log (f x) (f y) = some answer ↔
      PointDecoder.accepts P D A c mk e ι idx labels log = true ∧ Correct x y answer :=
  (decoder p).result_iff P D hA hc e ι idx labels log hK hG f x y hx hy answer

/-- Completeness needs only one unit of proportionality, with
no specified discrete logarithm base in the procedure. -/
theorem run_complete [Fintype J] (p : Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (model : Anti.Ordinary D A c)
    (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (hmk : Finish.Represents D A c mk) (e : I →+* K) (ι : J →+* K)
    (idx : I ≃ Fin (s*s)) (labels : J ≃ Fin ((s*s)^2))
    (W : Projection K ((s*s)^d-1) (Square.remaining n (s*s)))
    (log : E → ZMod (Square.remaining n (s*s))) (ht : Finish.Relative D W log)
    (hG : Fintype.card G=2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run p P D A c mk e ι idx labels log (f x) (f y) = some answer ∧
      Correct x y answer :=
  (decoder p).complete P D hA hc e ι idx labels log hK hG f x y hx hy model hmk W ht

end BinaryTwo
