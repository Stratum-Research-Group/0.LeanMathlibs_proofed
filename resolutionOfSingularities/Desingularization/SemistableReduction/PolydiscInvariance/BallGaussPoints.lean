import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.NormalizationPreservesCoeffs
import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormRescale
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem ballGaussPointProperties_of_gaussExtensionProperties (hB : SubalgebraSpectrumProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hSA : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k)
    (hML : LogCharts.TaylorStableIdealMonomial k) (hCB : TranslationBallCommutes k) (hGE : GaussExtensionProperties k) : BallGaussPointProperties k where
  val := fun C q r hb _ hx hr hfix => BallGaussPointProperties.ring_eq_top_of_isInvariantUnderPolydisc hB hRS hSA hDeformationExtensionProperties hK hML C q r hb hx hr hfix
  ex := BallGaussPointProperties.exists_isGaussPointOfBall k hB hWeightedBoundProperties hRS hSA hDeformationExtensionProperties hK hML hCB
  cmp := BallGaussPointProperties.isInvariantUnderPolydisc_of_preservesCoeffs_rescale k hWeightedBoundProperties hDeformationExtensionProperties
  gauss := BallGaussPointProperties.toFun_eq_gaussNorm_rescaleSeries k hWeightedBoundProperties hGE
  ballExt := BallGaussPointProperties.isInvariantUnderBall_of_isGaussExtension k hWeightedBoundProperties hSA hDeformationExtensionProperties hGE

theorem preservesNormalizationLocalizations_of_normalizationFinite (hB : SubalgebraSpectrumProperties k) (hN : NormalizationFinite k) (hK : CoeffPreservationProperties k) (hS : CoeffSpanProperties k) : PreservesNormalizationLocalizations k :=
  fun τ A B y hτ hA hF hAB hKB hy => BallGaussPointProperties.preservesCoeffs_of_mem_spec_normalization hB hN hK hS τ A B y hτ hA hF hAB hKB hy

end Desingularization.SemistableReduction.CubeTranslations
