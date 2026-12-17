import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicationScheme
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageChartsOverPrimeField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SharpFamily
universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

def LocalUniformizationThickOfDimLEOfCharP (p : ℕ) (m : ℕ) : Prop := ∀ (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] [CharP κ p], Desingularization.LogResolution.FFiniteRings.PDegree.LocalUniformizationThickOfDimLE κ m

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def AllDimsOfCharPOfFFiniteGrounds (p : ℕ) [CharP k p] : Prop := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.StrictLogResolutionFFinite.{u} → (∀ m, LocalUniformizationThickOfDimLEOfCharP.{u} p m) → ∀ n, ChartsAlongAxesAfterGaussExtension k n

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
