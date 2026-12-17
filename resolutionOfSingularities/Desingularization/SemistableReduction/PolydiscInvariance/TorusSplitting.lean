import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTori
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

theorem torusSplitsAlongWeightBasis (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : TorusSplitsAlongWeightBasis k := by
  intro K _ _ j G tor hT
  obtain ⟨r, χ, t, hV, -, h1, h2⟩ := WeightLattice.exists_coordinateTori_of_isTorusPresentation hWeightedBoundProperties hA hB G tor hT
  exact ⟨r, χ, t, hV, h1, h2⟩

end Desingularization.SemistableReduction.CubeTranslations
