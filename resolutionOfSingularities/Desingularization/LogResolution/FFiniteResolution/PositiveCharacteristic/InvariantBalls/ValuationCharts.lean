import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ChartsAlongAxes
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.HahnFieldAmbient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroundField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.IsometricGaussExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageChartCorrespondence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AmbientSetupProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem valuationCharts_of_familyExtendsToGaussExtension (hHahnFieldIsLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hFE : FamilyExtendsToGaussExtension k) (g2 : LocalMonomializationOverGroundOfCharP k) (g7 : ExistsImageCoordinateTranslationWithAffineCenter k) (g7' : DirectionExtendsAlongGaussExtension k) (g8 : ChartOverGroundLifts k) (g9 : StableChartKeepsFamilyOfThick k)
    (hRepExtendsToGaussExt : RepresentationExtendsToGaussExtension k) (hTorusOfVariableIsFamily : TorusOfVariableIsFamily k) (hExistsStableTranslationChart : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}) (hLocalUniformizationThick : ∀ m, LocalUniformizationThickOfDimLEOfCharP.{u} (ringExpChar k) m) (n : ℕ) :
    ChartsAlongAxesAfterGaussExtension k n :=
  chartsAlongAxesAfterGaussExtension_of_stableChart k hExistsStableTranslationChart hLocalUniformizationThick (@pointIsValuation k _ _) (@setupProperties k _ _) (@hFE) (existsUniversalAmbientFieldLargeResidue_of_hahnField k hHahnFieldIsLargeComplete)
    (@setupImageIsAffineOverGround_of_setupProperties k _ _ (@essFiniteTypeOfIntermediateField k _ _) (@setupProperties k _ _)) g2 (@imageIsThickOfBallInvariant k _ _)
    (@embeddingExtendsToGaussExtension_of_isometric k _ _ (@isometricEmbeddingExtendsToGauss k _ _)) (@familyGivesAmbientFamily k _ _) (@torusMapsToTorus k _ _) (@g7) (@g7') (@g8) (@g9)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gaussExtensionInvariantUnderBall k _ _) (@hRepExtendsToGaussExt) (@hTorusOfVariableIsFamily) n

theorem charP_of_familyExtendsToGaussExtension (p : ℕ) [Fact p.Prime] [CharP k p] (hHahnFieldIsLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hFE : FamilyExtendsToGaussExtension k) (g2 : LocalMonomializationOverGroundOfCharP k) (g7 : ExistsImageCoordinateTranslationWithAffineCenter k)
    (g7' : DirectionExtendsAlongGaussExtension k) (g8 : ChartOverGroundLifts k) (g9 : StableChartKeepsFamilyOfThick k) (hRepExtendsToGaussExt : RepresentationExtendsToGaussExtension k) (hTorusOfVariableIsFamily : TorusOfVariableIsFamily k) : AllDimsOfCharPOfFFiniteGrounds k p := by
  intro hExistsStableTranslationChart hLocalUniformizationThick n
  obtain rfl : p = ringExpChar k := by
    haveI : ExpChar k p := ExpChar.prime Fact.out
    exact (ringExpChar.eq k p).symm
  exact valuationCharts_of_familyExtendsToGaussExtension k hHahnFieldIsLargeComplete (@hFE) g2 (@g7) (@g7') (@g8) (@g9) (@hRepExtendsToGaussExt) (@hTorusOfVariableIsFamily) hExistsStableTranslationChart hLocalUniformizationThick n

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
