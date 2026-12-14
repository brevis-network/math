import BinaryPT.Branches
import BinaryPT.Rabin
import BinaryPT.ListMapDedup

/-!
# Validation of arbitrary binary coefficient lists

The irreducibility test uses a degree computed from the supplied
polynomial. In particular, a large binary degree with short lists
does not cause a loop of that length.
-/

namespace BinaryPT.Request

theorem check : P word test := by
  have one := P.const word (1 : ZMod 2)
  have hlen := modulus.length.eq (degree.nadd (P.const word 1))
  have htop := ((PField.zmodTwo word).denseTop modulus).eq (degree.pair one)
  have hpoly := (hlen.band htop).band modulus.binaryRabin
  have hbase := (hpoly.band (base.length.eq degree)).band (one.mem base)
  exact (hbase.band (target.length.eq degree)).band (one.mem target)

end BinaryPT.Request
