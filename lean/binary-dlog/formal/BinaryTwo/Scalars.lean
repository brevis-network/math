import BinaryTwo.Parameters
import BinaryHermite.Scalars

/-! # The square-field decoder uses the same projected scalar arithmetic -/

namespace BinaryTwo

variable {n a s d C : ℕ}

/-- The geometric construction uses d=2n with n at least two. -/
theorem Size.scalars (sz : Size d s) (hd : d=2*n) (hn : 2 ≤ n)
    (ha : s=2^a) (hC : 5 ≤ C) :
    BinaryHermite.Scalars n a (s*s) d C :=
  ⟨hn,by rw [ha,two_mul,pow_add],hd,hC,sz.d_le⟩

theorem Size.scalars_log (sz : Size d s) (hd : d=2*n) (hn : 2 ≤ n) (hC : 5 ≤ C) :
    BinaryHermite.Scalars n s.log2 (s*s) d C :=
  sz.scalars hd hn sz.power hC

theorem Parameters.scalars (hn : 2 ≤ n) (hC : 5 ≤ C) :
    BinaryHermite.Scalars n (k (2*n)) (q (2*n)) (2*n) C :=
  (size (by omega : 2 ≤ 2*n)).scalars rfl hn rfl hC

end BinaryTwo
