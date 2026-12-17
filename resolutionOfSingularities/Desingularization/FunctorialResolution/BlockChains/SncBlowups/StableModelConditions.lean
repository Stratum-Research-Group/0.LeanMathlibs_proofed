import Desingularization.SemistableReduction.SncBlowups.StableModelConditions
import Desingularization.FunctorialResolution.BlockChains.LogChartAlgebra.BlowupCompositionStability
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ChartsOfGaussPointSupport
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CubeChartsUniformization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GoodSncLociIdeals
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalDominatingModels
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalPresentationData
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalPrincipalizationOrCube
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LocalizationPreserves
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LogResolutionGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.MonomialIdealProperties
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.PrincipalizationCalculus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.PrincipalizingBlowupGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.RegularFromStableModel
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ResolutionFrameOfCutStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.RestrictionNearLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupAboveStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupNextStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealOfPreserved
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealSncNearClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealsRestrictPullBack
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSingularLocusIdeal
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModel
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StratumClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StrictStability
namespace Desingularization.SemistableReduction.SingularLocusIdeals.StableModels

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties (hKeep : CoeffPreservationProperties k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.strictlyStableProperties_of_stableIdealClosureProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hKeep hTor hStableBasics

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves (hKeep : CoeffPreservationProperties k) (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : BallFamilies.HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localizationPreserves (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) hTor
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor) hLocFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.modelAsFrame (k := k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hLocFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.invariantOpenClosureStable (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.InvariantOpenClosureStable k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.invariantOpenClosureStable_of_localizationProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hStableBasics hLocFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.monomialIdealProperties (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : CoeffPreservationProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.monomialIdealProperties (k := k) hFacts (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hKeep

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsLogResolutionGoodLocus (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hTor : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsLogResolutionGoodLocus (k := k) hFacts hToricRes hExtUp hChF hKeep hTor (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.unitRadiusSncOfLocalization (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.unitRadiusSncOfLocalization_of_existsLocalization (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) hLocEx

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stratumClosureProperties (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k)
    (hTor : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumClosureProperties k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stratumClosureProperties_of_strictlyStableProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (sncLogCoordProperties hGoodChart hMonoForm) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.resolutionFrameOfCutStratum (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ResolutionFrameOfCutStratum k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.resolutionFrameOfCutStratum (k := k) (BirationalAlgebra.ChartProperties.trdegResidueEqEffPlusRank k) (consequencesOfCut hGoodChart hMonoForm) hResCod
    (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stableIdealsRestrictAndPullBack (hKeep : CoeffPreservationProperties k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stableIdealsRestrictAndPullBack (k := k) (normalizedClosureProperties) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) hTor hKeep

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.deltaIdealStableGeneratedByMinors (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.DeltaIdealStableGeneratedByMinors k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.deltaIdealStableGeneratedByMinors (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (normalizedClosureProperties) hTor hKeep

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.principalizationCalculus (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.principalizationCalculus (k := k) hFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupPrincipalizesGoodLocus (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupPrincipalizesGoodLocus (k := k) hFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableSncModel (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableSncModel_of_existsLogResolutionGoodLocus (k := k) hFacts (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.principalizationCalculus hFacts) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupPrincipalizesGoodLocus hFacts)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.monomialIdealProperties hFacts hKeep) (BirationalAlgebra.ChartProperties.integralClosureEqOfNormEq k)
    (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.restrictionGoodNearLocus (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.RestrictionGoodNearLocus k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.restrictionGoodNearLocus (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (sncLogCoordProperties hGoodChart hMonoForm) (consequencesOfCut hGoodChart hMonoForm)
    (stratumSncForTrace hGoodChart hMonoForm) (normalizedClosureProperties)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.sncOfFiniteCoverBlowup (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localGeneration_of_integralClosure (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (normalizedClosureProperties) (affineChart_of_goodChart_of_monomialForm hGoodChart hMonoForm)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableIdealSncNearClosure (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableIdealSncNearClosure (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) hFacts.so hRestrictEx (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.resolutionFrameOfCutStratum hGoodChart hMonoForm hResCod)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stableIdealsRestrictAndPullBack hKeep hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.deltaIdealStableGeneratedByMinors hKeep hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableSncModel hChF hExtUp hFacts hKeep hTor hToricRes) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.restrictionGoodNearLocus hGoodChart hMonoForm)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.sncOfFiniteCoverBlowup hGoodChart hMonoForm) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor)
    (consequencesOfCut hGoodChart hMonoForm) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.monomialIdealProperties hFacts hKeep)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupSncAtNextStratum (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAtNextStratum_of_perfectBaseField (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (BirationalAlgebra.ChartProperties.gradingProperties k) hFacts.so
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor) hLocEx hLocFacts
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves hKeep hLocFacts hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame hLocFacts)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.invariantOpenClosureStable hLocFacts hStableBasics) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.monomialIdealProperties hFacts hKeep)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.unitRadiusSncOfLocalization hLocEx)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stratumClosureProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableIdealSncNearClosure hChF hExtUp hFacts hGoodChart hKeep hMonoForm hResCod hRestrictEx hStableBasics
      hTor hToricRes)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.boundaryStrataProperties (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.boundaryStrataProperties_of_krullProperty (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.krullProperty k)
    (sncLogCoordProperties hGoodChart hMonoForm) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupSncAboveStrata (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAboveStrata (k := k)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupSncAtNextStratum hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.boundaryStrataProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves hKeep hLocFacts hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame hLocFacts) hFacts.so hLocEx
    (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.goodSncLociStableIdeals (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.goodSncLociStableIdeals (k := k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hFacts.go hGoodInv

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsRefinementOfSmallerCodim (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k) (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k)
    (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsRefinementOfSmallerCodim (k := k)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupSncAboveStrata hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsBlowupPrincipalizesGoodLocus hFacts) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.principalizationCalculus hFacts)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.goodSncLociStableIdeals hFacts hGoodInv) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.boundaryStrataProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stratumClosureProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves hKeep hLocFacts hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame hLocFacts)
    (sncLogCoordProperties hGoodChart hMonoForm) hLocEx hFacts.so (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.tubeTopology k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableSingularLocusIdeal (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hKeep : CoeffPreservationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableSingularLocusIdeal_of_jacobianFailureLocusIsStable (k := k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.closureExtensionProperties k)
    (sncLogCoordProperties hGoodChart hMonoForm) (jacobianFailureLocusIsStable) (jacobianCriterionIffCut hGoodChart hMonoForm)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.monomialIdealProperties hFacts hKeep)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.chartsOfGaussPointSupport (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ChartsOfGaussPointSupport k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.chartsOfGaussPointSupport_of_logResolution (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.tubeTopology k)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableSingularLocusIdeal hFacts hGoodChart hKeep hMonoForm hStableBasics hTor)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsStableIdealSncNearClosure hChF hExtUp hFacts hGoodChart hKeep hMonoForm hResCod hRestrictEx hStableBasics
      hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves hKeep hLocFacts hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame hLocFacts)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.invariantOpenClosureStable hLocFacts hStableBasics) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.principalizationCalculus hFacts) hFacts.so hLocEx hLocFacts

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.gaussPointMemClass (hGamF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hKeep : CoeffPreservationProperties k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GaussPointMemClass k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.gaussPointClosure_isStable (k := k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hGaussPointUnique hStableBasics hGamF
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.strictlyStableProperties hKeep hStableBasics hTor)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsModelNearClassOfCube (hCalc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k) (hFoundational : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hSysEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsModelNearClassOfCube_of_existsCubeSystem (k := k) hFoundational hFamL hCalc hSysEx hPSliceAll
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsRefinementOfSmallerCodim hChF hExtUp hFacts hGoodChart hGoodInv hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.allChartsOfCubeLocalUniformization (hCalc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hGamF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k)
    (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hGoodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k)
    (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hFoundational : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hSysEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.AllChartsOfCubeLocalUniformization k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.allChartsOfCubeLocalUniformization_of_existsModelNearClassOfCube (k := k)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsRefinementOfSmallerCodim hChF hExtUp hFacts hGoodChart hGoodInv hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.chartsOfGaussPointSupport hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.gaussPointMemClass hGamF hKeep hGaussPointUnique hStableBasics hTor) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.goodSncLociStableIdeals hFacts hGoodInv)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.modelAsFrame hLocFacts) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.principalizationCalculus hFacts) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localizationPreserves hKeep hLocFacts hStableBasics hTor)
    hFacts.so hLocEx (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k)
    (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.existsModelNearClassOfCube hCalc hChF hExtUp hFacts hFamL hGoodChart hGoodInv hKeep hFoundational hLocEx hLocFacts
      hMonoForm hPSliceAll hResCod hRestrictEx hStableBasics hSysEx hTor hToricRes)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.centeredPointDataAtGaussPoint (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentredPointDataAtGaussPoint k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localPresentationDataAt (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (BirationalAlgebra.ChartProperties.valuationPointAxioms k) hChF hGaussPointUnique hWeightedBoundProperties hAlgW

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stableIdealOfPreservedIdeal (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hChainLifts' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hStableIdealSheaf : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stableIdealOfPreservedIdeal (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.closureExtensionProperties k) hChF hStableIdealSheaf hChainLifts' hExtUp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.keptRegularComesFromStableModel (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hChainLifts' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hLocBlow : ChartComesFromInvariantBlowup k) (hRegSnc : RegularChartLogCoordCorrespondence k) (hStableIdealSheaf : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.KeptRegularComesFromStableModel k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.keptRegularComesFromStableModel (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)
    hChF hLocBlow (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.stableIdealOfPreservedIdeal hChF hChainLifts' hExtUp hStableIdealSheaf) hRegSnc

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localPrincipalizationOrCube (n : ℕ) (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hChainLifts' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k)
    (hCubeCen : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hFamL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hGExtF : GaussExtensionProperties k)
    (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) (hGamF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hGaussCube : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hKUpStab3 : ExistsStableChartAtMultiGaussExtension k n)
    (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGaussPointSeparation : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k) (hLocBlow : ChartComesFromInvariantBlowup k)
    (hRegSnc : RegularChartLogCoordCorrespondence k) (hRhoF : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k) (hStableIdealSheaf : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hTorCar3 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.TorusCarriedAndCubeTorusOfVariables k)
    (hTorSplit : TorusSplitsAlongWeightBasis k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalPrincipalizationOrCube k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localPrincipalizationOrCube (k := k) n (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) hGaussPointUnique hGaussPointSeparation hGamF hChF hChainLifts'
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.centeredPointDataAtGaussPoint hAlgW hChF hWeightedBoundProperties hGaussPointUnique) hTorSplit hKUpStab3 hTorCar3
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.keptRegularComesFromStableModel hChF hChainLifts' hExtUp hLocBlow hRegSnc hStableIdealSheaf) hGExtF hGaussCube hCubeCen
    hRhoF hFamL

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.hasLocalDominatingModelsUpToDim (n : ℕ) (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hCalc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hChainLifts' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hCubeCen : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hGExtF : GaussExtensionProperties k) (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k)
    (hGamF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hGaussCube : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) (hKUpStab3 : ExistsStableChartAtMultiGaussExtension k n) (hKeep : CoeffPreservationProperties k)
    (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGaussPointSeparation : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k) (hFoundational : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hLocBlow : ChartComesFromInvariantBlowup k)
    (hLocEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hLocFacts : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) (hRegSnc : RegularChartLogCoordCorrespondence k) (hResCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k)
    (hRestrictEx : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k) (hRhoF : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k) (hStableIdealSheaf : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hStableBasics : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (hSysEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hTorCar3 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.TorusCarriedAndCubeTorusOfVariables k) (hTorSplit : TorusSplitsAlongWeightBasis k) (hToricRes : BallPresentations.ToricResolution k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.hasLocalDominatingModelsUpToDim_of_allChartsOfCube (k := k) n
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.allChartsOfCubeLocalUniformization hCalc hChF hExtUp hFacts hFamL hGamF hGoodChart hGoodInv hKeep hGaussPointUnique hFoundational
      hLocEx hLocFacts hMonoForm hPSliceAll hResCod hRestrictEx hStableBasics hSysEx hTor
      hToricRes)
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableModels.localPrincipalizationOrCube n hAlgW hChF hChainLifts' hCubeCen hExtUp hFamL hGExtF hWeightedBoundProperties hGamF hGaussCube
      hKUpStab3 hGaussPointUnique hGaussPointSeparation hLocBlow hRegSnc hRhoF hStableIdealSheaf hTorCar3 hTorSplit)

end Desingularization.SemistableReduction.SingularLocusIdeals.StableModels
