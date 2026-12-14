import BinaryTwo.Scalars
import BinaryHermite.Square

/-! # The square base and the arithmetic with the cutoff 2q -/

namespace BinaryTwo

variable {n a s d : ℕ}

theorem Size.square (sz : Size d s) (hd : d=2*n) (hn : 2 ≤ n) (ha : s=2^a) :
    BinaryHermite.Square n a (s*s) d :=
  ⟨hn,by rw [ha,two_mul,pow_add],hd,sz.d_le⟩

theorem Size.square_log (sz : Size d s) (hd : d=2*n) (hn : 2 ≤ n) :
    BinaryHermite.Square n s.log2 (s*s) d :=
  sz.square hd hn sz.power

theorem Parameters.square (hn : 2 ≤ n) :
    BinaryHermite.Square n (k (2*n)) (q (2*n)) (2*n) :=
  (size (by omega : 2 ≤ 2*n)).square rfl hn rfl

end BinaryTwo
