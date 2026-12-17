import Desingularization.LogResolution.StableChartRefinement.ThetaPushNearPointHahn
import Desingularization.LogResolution.StableChartRefinement.AdditiveThetaPush
import Desingularization.LogResolution.StableChartRefinement.GaussCloseTransitionOfUniformNearness
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness

open Desingularization.LogResolution.LocalMonomialization

theorem thetaPush_additive_hahn : ThetaPushAdditiveHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hC := uniformlyNearOfClose_hahn_of_uniformizableAtImageAmbient uniformizable_atImageAmbient k κ p hrk κg K₀ j T N n nA a FF ℓA X Y H
  exact thetaPushAdditive_of_transitionAddGaussClose hBig Y H.preserves_center_lowers_corank H.moves_points_over_valuation H.ga (thetaPushNearPoint_of_uniformlyNearOfClose hBig Y H.preserves_center_lowers_corank H.ga hC)
    (transitionAddGaussClose_of_uniformlyNearOfClose hBig Y H.preserves_center_lowers_corank H.moves_points_over_valuation H.ga hC)

end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
