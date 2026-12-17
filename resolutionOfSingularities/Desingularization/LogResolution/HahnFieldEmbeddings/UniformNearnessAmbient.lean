import Desingularization.LogResolution.HahnFieldEmbeddings.UniformNearnessOfMonomialization
import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.LocalMonomialization
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemma
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem uniformlyNearOfCloseAmbient : Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness.UniformlyNearOfCloseAmbient.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H hJ hE₁ hF₁
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk).2
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 :=
    (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk).1.normValuation_algebraMap_eq_one
  have hvt : Henselization.IsTrivialOn k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := hw
  have hEK : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) := H.hasLocalMonomialization_adjoinTuple
  exact PointThroughImage.uniformlyNearOfClose_of_hasLocalMonomialization hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hvt) (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsExtensionOfNearPoint_of_isTrivialOn hvt) hEK
    (hJ k κ p hrk κg (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    (Desingularization.LogResolution.PushedBall.PushedBall.pushedBallLemmaOfMem k κ p hrk κg (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    Y H.preserves_center_lowers_corank hE₁ hF₁

end Desingularization.LogResolution.AdditiveWords
