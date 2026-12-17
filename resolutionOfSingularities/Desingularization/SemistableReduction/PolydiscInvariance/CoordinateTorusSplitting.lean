import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTori
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem torusSplitsIntoCoordinateTori (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : TorusSplitsIntoCoordinateTori k := by
  intro K _ _ j G tor hT
  exact WeightLattice.exists_coordinateTori_of_isTorusPresentation hWeightedBoundProperties hA hB G tor hT

theorem preservedByTorusOfBasisTori (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : PreservedByTorusOfBasisTori k := by
  intro K _ _ j r G tor K₀ χ σ _ t x hT hV hK₀ hχ ht
  exact WeightLattice.preservesCoeffs_spanIn_of_coordinateTori hA hB G tor K₀ χ t x hT hV hK₀ hχ ht

end Desingularization.SemistableReduction.CubeTranslations
