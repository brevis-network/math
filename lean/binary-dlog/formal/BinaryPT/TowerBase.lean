import BinaryCircle.SmallModels

/-!
# The maps of the polynomial tower

These are the maps in `Fields.of_modulus`. Keeping the degree and
the ambient modulus as the only parameters lets the two smaller
fields be used before any input element is embedded.
-/

namespace BinaryPT.Tower

open BinaryCircle
open BinaryCircle.SmallField (Base Quadratic enc labels quadraticInput)
open BinaryTwo.Parameters (q)

variable {n : ℕ} (hn : 4 ≤ n) (f : Rabin.Modulus (Base n hn) (2*n))

theorem quadratic_dvd (n : ℕ) :
    2*(q (2*n)).log2 ∣ (q (2*n)).log2*(2*n) :=
  ⟨n, by ring⟩

def quadraticMap : Quadratic n hn →+* f.Extension :=
  (quadraticInput n hn).inject (Fields.modulus_basis hn f) (quadratic_dvd n)
    (SmallField.model_card _ _) (Fields.modulus_binary_card hn f)

def baseMap : Base n hn →+* Quadratic n hn :=
  TowerBasis.baseMap (enc n hn) (labels n hn) (quadraticMap hn f)

theorem tower :
    algebraMap (Base n hn) f.Extension = (quadraticMap hn f).comp (baseMap hn f) :=
  TowerBasis.tower (enc n hn) (labels n hn) (quadraticMap hn f)

theorem scalarTower :
    let _ := (baseMap hn f).toAlgebra
    let _ := (quadraticMap hn f).toAlgebra
    IsScalarTower (Base n hn) (Quadratic n hn) f.Extension := by
  let _ := (baseMap hn f).toAlgebra
  let _ := (quadraticMap hn f).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (tower hn f)

end BinaryPT.Tower
