import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalRefinementOfInputs
import Desingularization.FunctorialResolution.BlockChains.LogChartAlgebra.BlowupCompositionStability
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallCodimOfGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamily
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyExtension
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyHasseNorm
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BlowupChainLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimDimensionRankBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeExistence
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeTorusBalls
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.EquivariantChainLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussPointGenerization
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IdealOperationStability
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialIdealStability
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.ResolutionCodimCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictedFrame
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictionToClosure
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictionUnitCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableIdealNorm
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableIdealSheaf
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StrictlyStableIdealExtension
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorificationBlowupWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorusPresentationChains
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallDescent
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ChartsOfGaussPointPrincipalization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ChartsOfGaussPointSupport
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GoodSncLociIdeals
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalizationPreserves
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LogResolutionGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.MonomialIdealProperties
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.PrincipalizationCalculus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.PrincipalizingBlowupGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ResolutionFrameOfCutStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.RestrictionNearLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupAboveStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupNextStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealSncNearClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealsRestrictPullBack
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSingularLocusIdeal
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModel
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StratumClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StrictStability
namespace Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
  (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n)
include k p n hE
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeTorusCompatible : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeTorusCompatible_of_perfectBaseField k
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.wallIdealsPrincipal : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIdealsPrincipal k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsMuPowerGrading : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsMuPowerGrading k
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.wallIsInvariantOpen : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIsInvariantOpen k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.deltaIdealStableGeneratedByMinors : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.DeltaIdealStableGeneratedByMinors k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.deltaIdealStableGeneratedByMinors
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballsPreservePoints : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallsPreservePoints k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballsPreservePoints_of_taylorBallProperties k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuativeCriterion k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.presentationChainWordProperties_of_torusPresentations k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cube_preserves_good : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubePreservesGood_of_taylorBall k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationFinite k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsLogChartNearPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartSaturatedExtension k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartPointHasLogCoord k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_cube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCube k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsCube_of_chartAndSeriesTheories k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationFinite k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsLogChartNearPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartSaturatedExtension k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartPointHasLogCoord k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.carrierBaseChange k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveOfIsUnitLogJacobian k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.blowupCompositionStable : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BirationalAlgebra.blowupCompositionStable k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupComp k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isStableUnderIdealOps k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.MonomialIdealStrictlyStable k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.monomialIdealStrictlyStable k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToEquivariant : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToEquivariant k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.chainLiftsToEquivariant k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.carrierBaseChange k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveOfIsUnitLogJacobian k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.stableIdealSheafProperties_of_closureExtension k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.gaussPointGenerizationProperties_of_goodDescends k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.krullProperty k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.torificationBlowupPreservesGoodOnWall : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificationBlowupPreservesGoodOnWall k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.torificationBlowupPreservesGoodOnWall k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsMuPowerGrading k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.wallIdealsPrincipal k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.wallIsInvariantOpen k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.torificationBlowupPreservesGood k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.maximalIdealMonomialOfCodZero : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MaximalIdealMonomialOfCodZero k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.maximalIdealMonomialOfCodZero k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowupOpen : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.chainLiftsToBlowupOpen k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorCoeffIdealMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToEquivariant k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowup : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.ChainLiftsToBlowup k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.chainLiftsToBlowup k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowupOpen k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal.extendStrictlyStableIdeal_of_closureExtensionProperties k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowupOpen k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.blowupCompositionStable k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.restrictionGoodNearLocus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.RestrictionGoodNearLocus k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.restrictionGoodNearLocus
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.stratumSncForTrace k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.goodLocusInvariant : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.goodLocusInvariant k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableIdealNormEq : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsStableIdealNormEq_of_extendStrictlyStableIdeal k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsLogChartNearPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartTaylorExistsUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartPointHasLogCoord k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorMapUniqueUpToReparametrization k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codAtOfCodimLE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.gaussPointUnique_of_gaussNormProperties k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.restrictionPreservesUnitCondition : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.restrictionPreservesUnitCondition k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveOfIsUnitLogJacobian k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.inducedPresentationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.stratumSncForTrace k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEOfRestriction : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.resolutionCodimCondition_of_gaussPointUnique k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEOfDominatingModel : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfDominatingModel k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.liftCodimCondition_of_gaussPointUnique k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeCodimLE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeCodimCondition_of_gaussPointUnique k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeProperties_of_gaussNormProperties k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeCodimLE k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationFinite k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codim_le_dim_add_rank : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLeDimAddRank_of_trdegResidueEqEffPlusRank k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.trdegResidueEqEffPlusRank k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.oneMemOfOneMemMonomialPart : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.OneMemOfOneMemMonomialPart k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.oneMemOfOneMemMonomialPart_of_coeffSpanProperties k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codAtOfCodimLE k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.maximalIdealMonomialOfCodZero k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsBallFamily : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsBallFamily_of_taylorBall k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsLogChartNearPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.carrierOfBall k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballFamily_hasseNorm_le : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyHasseNormLE k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballFamilyHasseNormLE k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEBlowupAndUnitIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.CodimLEBlowupAndUnitIdeal k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.taylorCodimCondition_of_gaussPointUnique k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsRestrictedFrame : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsRestrictedFrame k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.goodSncLociStableIdeals : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.goodSncLociStableIdeals
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.goodLocusInvariant k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionFrameOfCutStratum : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ResolutionFrameOfCutStratum k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.resolutionFrameOfCutStratum
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.trdegResidueEqEffPlusRank k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEOfRestriction k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyResults : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k :=
  ⟨(Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToEquivariant k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowupOpen k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.goodLocusInvariant k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsHomogeneousLogCoord k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationFinite k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)⟩
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealClosureProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.stableIdealClosureProperties_of_theories k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosureEqOfNormEq k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_ballFamily_extension : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsBallFamilyExtension k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsBallFamilyExtension k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.translationBallCommutes k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveOfIsUnitLogJacobian k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeTorusCompatible k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballsPreservePoints k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsBallFamily k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_wallTorification : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallTorification k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallTorification k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.torificationBlowupPreservesGoodOnWall k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_wallQuotient : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallQuotient k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallQuotient k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationFinite k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizationInvariant k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsRestrictionToClosure : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsRestrictionToClosure k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.carrierBaseChange k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.inducedPresentationProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsRestrictedFrame k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.restrictionPreservesUnitCondition k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.sncOfFiniteCoverBlowup : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localGeneration_of_integralClosure
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsChartBlowupSnc k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.strictlyStableProperties_of_stableIdealClosureProperties
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealClosureProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k :=
  ⟨(Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtendsIdeal k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorCoeffIdealMonomial k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealClosureProperties k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowup k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIntegrallyClosed k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.isVariety_of_isOpen k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.invSpaceInter k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.isModel_self k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logBlowupLocalProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialIdealBoundsTaylor k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuation_le_of_gaussNorm_taylorCoeff_le k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealStrictlyStable k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.blowupCompositionStable k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.exists_pow_ideal_le k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.exists_mem_ideal_valuation_pos k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.pullback_isQuasiCoherent k p n hE)⟩
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsLogResolutionGoodLocus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsLogResolutionGoodLocus
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.toricResolution_global k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealsRestrictAndPullBack : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stableIdealsRestrictAndPullBack
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.monomialIdealProperties
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsBlowupPrincipalizesGoodLocus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupPrincipalizesGoodLocus
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stratumClosureProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumClosureProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stratumClosureProperties_of_strictlyStableProperties
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.boundaryStrataProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.boundaryStrataProperties_of_krullProperty
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.krullProperty k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.principalizationCalculus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.principalizationCalculus
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.standingHypotheses : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k :=
  ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosureInvariant k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuativeCriterion k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.closureExtensionProperties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.krullProperty k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.tubeTopology k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.trdegResidueEqEffPlusRank k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsLogChartNearPoint k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartPointHasLogCoord k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartSaturatedExtension k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logChartTaylorExistsUnique k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorPreservesMonomialDivisor k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.torusActsByAutomorphisms k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.reparametrizationGaussNorm k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logCoordSeparatingTranscendenceBasis k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorStableIdealMonomial k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEBlowupAndUnitIdeal k p n hE)⟩
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsLocalization
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.standingHypotheses k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyResults k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.localizationProperties_of_familyResults
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.standingHypotheses k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyResults k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEOfDominatingModel k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.modelAsFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.modelAsFrame
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationPreserves : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localizationPreserves
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableSncModel : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableSncModel_of_existsLogResolutionGoodLocus
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.principalizationCalculus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsBlowupPrincipalizesGoodLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsLogResolutionGoodLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosureEqOfNormEq k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.unitRadiusSncOfLocalization : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.unitRadiusSncOfLocalization_of_existsLocalization
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.invariantOpenClosureStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.InvariantOpenClosureStable k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.invariantOpenClosureStable_of_localizationProperties
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealClosureProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialMemIntegralClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialMemIntegralClosure k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.monomialMemIntegralClosure k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.oneMemOfOneMemMonomialPart k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.isModel_self k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballFamily_codim_le : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballCodimCondition_of_gaussPointUnique k
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyChainProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodDescendsFromGenericTranslate k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.gaussPointUnique k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorBallProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuativeCriterion k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.detects_of_codim_zero : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DetectsOfCodimZero k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.detectsOfCodimZero_of_monomialMemIntegralClosure k
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialMemIntegralClosure k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.extendStrictlyStableIdeal k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.chainLiftsToBlowupOpen k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stabilityProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.logBlowupLocalProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodLocusIsOpen k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.taylorCoeffIdealMonomial k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.monomialIdealBoundsTaylor k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gaussNormProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableIdealSncNearClosure : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableIdealSncNearClosure
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsRestrictionToClosure k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.resolutionFrameOfCutStratum k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stableIdealsRestrictAndPullBack k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.deltaIdealStableGeneratedByMinors k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableSncModel k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.restrictionGoodNearLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.sncOfFiniteCoverBlowup k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.consequencesOfCut k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.semistableReductionInputs : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.SemistableReductionInputs k :=
  ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.standingHypotheses k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyResults k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_cube k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cubeProperties k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.cube_preserves_good k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_wallTorification k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_wallQuotient k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.detects_of_codim_zero k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_ballFamily_extension k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballFamily_codim_le k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.ballFamily_hasseNorm_le k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableIdealNormEq k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codimLEOfDominatingModel k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.cubePullbackIdeals k p n hE),
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.cubeBlowupLiesOverBlowup k p n hE),
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.codim_le_dim_add_rank k p n hE)⟩
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_blowup_snc_at_next_stratum : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAtNextStratum_of_perfectBaseField
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.gradingProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationPreserves k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.modelAsFrame k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.invariantOpenClosureStable k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsLogResolutionGoodLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.unitRadiusSncOfLocalization k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stratumClosureProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableIdealSncNearClosure k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_blowup_snc_above_strata : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAboveStrata
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_blowup_snc_at_next_stratum k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.boundaryStrataProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationPreserves k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.modelAsFrame k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_refinement_of_smaller_codim : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k := by
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsRefinementOfSmallerCodim
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_blowup_snc_above_strata k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsLogResolutionGoodLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsBlowupPrincipalizesGoodLocus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.principalizationCalculus k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.goodSncLociStableIdeals k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.boundaryStrataProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.stratumClosureProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.localizationPreserves k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.modelAsFrame k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_localization k p n hE)
    (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.valuationPoint_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.birationalModel_properties k p n hE)
    (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.tubeTopology k p n hE)
end Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions
