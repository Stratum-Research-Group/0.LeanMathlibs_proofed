import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.ResolutionIsoOverRegularLocus
import Desingularization.SemistableReduction.SchemeModels.ResolutionOfSeparatedSchemes
import Desingularization.SemistableReduction.SchemeModels.TrivialChainsFromLocalRefinement
import Desingularization.SemistableReduction.SchemeModels.ModelOfProjectiveVariety
import Desingularization.SemistableReduction.SchemeModels.OpennessOfRegularLocus
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.CoherenceOfIdealSheaves
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.SchemeModels.GradedFrames.InitialFrameOfModel
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.ExistenceOfCenters
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.RegularModelOfInitialFrame
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfPullback
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModel
import Desingularization.SemistableReduction.SchemeModels.LogResolutionOfModels
import Desingularization.SemistableReduction.SchemeModels.BlowupModelIsoOffCenter
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
namespace Desingularization.SemistableReduction.SchemeModels
universe u

theorem resolutionIsoOverRegularLocus_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.ResolutionIsoOverRegularLocus k n := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hSR := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hVC := existsValuationCenter k
  have hRS := regularOfStrictNormalCrossings_of_sncIffRegularParameters k hSR
  have hVM := isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSP
  have hPL := isLocalRing_stalkSubalgebra k
  have hDU := dominationDeterminesPoint k
  have hChain := initialFrameTrivialChainProperty_of_localRefinementUpToDim k n hE
  have hMF := existsInitialFrameOfModel k hVM (goodOfRegularUnitIdeal_of_sncIffRegularParameters k hSR)
  exact resolutionIsoOverRegularLocus_of_modelProperties k n hChain (existsModelOfProjectiveVariety k)
    (regularLocusIsOpen k hDF) (stalkRegularIntegrallyClosedIff k)
    (existsBlowupModelIsoOffCenter k hDU hPL) (existsNormalizationModelIsoOverNormalLocus k
      (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k))
    (normalizedBlowup_eq_normalizationBlowup k) hVM (idealOfIdealSheafCoherent k hSP)
    (idealSheafOfCoherentIdeal k) (existsIdealSheafOfPullback k) hMF
    (regularModelOfInitialFrame k hNV hTR hVC hRS) (isIntegrallyClosed_of_isRegular k) (compatible_under_composition k) hPL hDU (notMemSupportOfOneMemIdeal k)

theorem resolutionOfSeparatedFiniteTypeSchemes_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.ResolutionOfSeparatedFiniteTypeSchemes k n := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hSR := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hVC := existsValuationCenter k
  have hRS := regularOfStrictNormalCrossings_of_sncIffRegularParameters k hSR
  have hVM := isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSP
  have hPL := isLocalRing_stalkSubalgebra k
  have hDU := dominationDeterminesPoint k
  have hChain := initialFrameTrivialChainProperty_of_localRefinementUpToDim k n hE
  have hMF := existsInitialFrameOfModel k hVM (goodOfRegularUnitIdeal_of_sncIffRegularParameters k hSR)
  exact resolutionOfSeparatedFiniteTypeSchemes_of_modelProperties k n hChain
    (regularLocusIsOpen k hDF) (stalkRegularIntegrallyClosedIff k)
    (existsBlowupModelIsoOffCenter k hDU hPL) (existsNormalizationModelIsoOverNormalLocus k
      (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k))
    (normalizedBlowup_eq_normalizationBlowup k) hVM (idealOfIdealSheafCoherent k hSP)
    (idealSheafOfCoherentIdeal k) (existsIdealSheafOfPullback k) hMF
    (regularModelOfInitialFrame k hNV hTR hVC hRS) (isIntegrallyClosed_of_isRegular k) (compatible_under_composition k) hPL hDU (notMemSupportOfOneMemIdeal k)

theorem logResolutionIsoOverRegularLocus_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.SchemeModels.LogResolutionIsoOverRegularLocus k n := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hSR := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hVC := existsValuationCenter k
  have hRS := regularOfStrictNormalCrossings_of_sncIffRegularParameters k hSR
  have hVM := isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSP
  have hPL := isLocalRing_stalkSubalgebra k
  have hDU := dominationDeterminesPoint k
  have hChain := initialFrameTrivialChainProperty_of_localRefinementUpToDim k n hE
  have hMF := existsInitialFrameOfModel k hVM (goodOfRegularUnitIdeal_of_sncIffRegularParameters k hSR)
  exact logResolutionIsoOverRegularLocus_of_modelProperties k n hChain (existsModelOfProjectiveVariety k)
    (regularLocusIsOpen k hDF) (stalkRegularIntegrallyClosedIff k)
    (existsBlowupModelIsoOffCenter k hDU hPL) (existsNormalizationModelIsoOverNormalLocus k
      (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k))
    (normalizedBlowup_eq_normalizationBlowup k) hVM (idealOfIdealSheafCoherent k hSP)
    (idealSheafOfCoherentIdeal k) (existsIdealSheafOfPullback k) hMF
    (regularNormalCrossingsModelOfInitialFrame k hNV hTR hVC hRS) (isIntegrallyClosed_of_isRegular k) (compatible_under_composition k) hPL hDU (notMemSupportOfOneMemIdeal k) hSR

theorem logResolutionOfSeparatedFiniteTypeSchemes_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.SchemeModels.LogResolutionOfSeparatedFiniteTypeSchemes k n := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hSR := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hVC := existsValuationCenter k
  have hRS := regularOfStrictNormalCrossings_of_sncIffRegularParameters k hSR
  have hVM := isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSP
  have hPL := isLocalRing_stalkSubalgebra k
  have hDU := dominationDeterminesPoint k
  have hChain := initialFrameTrivialChainProperty_of_localRefinementUpToDim k n hE
  have hMF := existsInitialFrameOfModel k hVM (goodOfRegularUnitIdeal_of_sncIffRegularParameters k hSR)
  exact logResolutionOfSeparatedFiniteTypeSchemes_of_modelProperties k n hChain
    (regularLocusIsOpen k hDF) (stalkRegularIntegrallyClosedIff k)
    (existsBlowupModelIsoOffCenter k hDU hPL) (existsNormalizationModelIsoOverNormalLocus k
      (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k))
    (normalizedBlowup_eq_normalizationBlowup k) hVM (idealOfIdealSheafCoherent k hSP)
    (idealSheafOfCoherentIdeal k) (existsIdealSheafOfPullback k) hMF
    (regularNormalCrossingsModelOfInitialFrame k hNV hTR hVC hRS) (isIntegrallyClosed_of_isRegular k) (compatible_under_composition k) hPL hDU (notMemSupportOfOneMemIdeal k) hSR

end Desingularization.SemistableReduction.SchemeModels
