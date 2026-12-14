import BinaryHecke.BridgeClass
import BinaryHecke.Checked
import BinaryHecke.ComplexDefinite
import BinaryHecke.CoordinateTrace
import BinaryHecke.CurveSearch
import BinaryHecke.DihedralPlaces
import BinaryHecke.ExplicitFunctions
import BinaryHecke.InertiaDirect
import BinaryHecke.MatrixCost
import BinaryHecke.MatrixReduction
import BinaryHecke.OddCertified
import BinaryHecke.OddCoordinates
import BinaryHecke.OddOld
import BinaryHecke.OddRows
import BinaryHecke.OldDescent
import BinaryHecke.OldSpectrum
import BinaryHecke.QuadraticBound
import BinaryHecke.RankOne
import BinaryHecke.RunCost
import BinaryHecke.SphericalCount
import BinaryHecke.TraceCoordinates
import BinaryHecke.TraceReduced
import BinaryHecke.WeakMark

/-!
# The Hecke system with integral and arithmetic inputs

The main computational entry point is BinaryHecke.Bridge.run.
Accepted answers are proved correct by Bridge.run_sound.
The additional hypotheses in Bridge.Arithmetic are used to prove
nonfailure in Bridge.run_complete. In particular the construction of
the arithmetic data for a given curve is external to that theorem.
-/
