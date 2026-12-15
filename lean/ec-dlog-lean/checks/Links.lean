import Expected
import ECSolve.Verification

/-!
Each proof is exactly the original theorem constant. The external kernel
checks that it inhabits the separately elaborated proposition.
-/
namespace ECSolve.Links

theorem search : Expected.search := ECSolve.elliptic_discrete_logarithm

theorem single : Expected.single := ECSolve.single_tape

end ECSolve.Links
