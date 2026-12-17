import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant
universe u
variable {k : Type u} [Field k] {j : ℕ}

def characterUnits (l : Fin j → ℤ) : (Fin j → kˣ) →* kˣ where
  toFun t := ∏ i, t i ^ l i
  map_one' := by simp
  map_mul' t t' := by simp [mul_zpow, Finset.prod_mul_distrib]

def character (l : Fin j → ℤ) : (Fin j → kˣ) →* k := (Units.coeHom k).comp (characterUnits l)

theorem character_apply (l : Fin j → ℤ) (t : Fin j → kˣ) : character l t = ((characterUnits l t : kˣ) : k) := rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant
