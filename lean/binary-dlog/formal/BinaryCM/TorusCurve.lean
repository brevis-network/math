import BinaryCM.TorusRoots
import BinaryCM.ODE

/-! Ellipticity of the short Weierstrass model for every complex period lattice. -/

noncomputable section

namespace BinaryCM

instance short_isElliptic (L : PeriodPair) : (short L).IsElliptic :=
  short_isElliptic_of_xy L (fun hz hw ↦ sub_mem_lattice_of_xy_eq L hz hw)

end BinaryCM
