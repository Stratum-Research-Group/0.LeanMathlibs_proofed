import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StrictStability
import Desingularization.SemistableReduction.SncBlowups.LocalizationPreserves
import Desingularization.SemistableReduction.SncBlowups.ModelAsFrame
import Desingularization.SemistableReduction.SncBlowups.InvariantOpenClosureStable
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealProperties
import Desingularization.SemistableReduction.SncBlowups.LogResolutionGoodLocus
import Desingularization.SemistableReduction.SncBlowups.UnitRadiusSncOfLocalization
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.SncBlowups.StratumClosure
import Desingularization.SemistableReduction.SncBlowups.ConsequencesOfCut
import Desingularization.SemistableReduction.SncBlowups.ResolutionFrameOfCutStratum
import Desingularization.SemistableReduction.SncBlowups.NormalizedClosurePerfectField
import Desingularization.SemistableReduction.SncBlowups.StableIdealsRestrictPullBack
import Desingularization.SemistableReduction.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.SemistableReduction.SncBlowups.PrincipalizationCalculus
import Desingularization.SemistableReduction.SncBlowups.PrincipalizingBlowupGoodLocus
import Desingularization.SemistableReduction.SncBlowups.StableSncModel
import Desingularization.SemistableReduction.SncBlowups.StratumSncTrace
import Desingularization.SemistableReduction.SncBlowups.RestrictionNearLocus
import Desingularization.SemistableReduction.SncBlowups.ChartBlowupGeneratesClosureIdeal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesFromResidue
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
import Desingularization.SemistableReduction.SncBlowups.BlowupIdentification
import Desingularization.SemistableReduction.SncBlowups.ConormalGeneratorOfDeltaPrincipal
import Desingularization.SemistableReduction.SncBlowups.ChartBlowupSnc
import Desingularization.SemistableReduction.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.SemistableReduction.SncBlowups.StableIdealSncNearClosure
import Desingularization.SemistableReduction.SncBlowups.SncBlowupNextStratum
import Desingularization.SemistableReduction.SncBlowups.BoundaryStrata
import Desingularization.SemistableReduction.SncBlowups.SncBlowupAboveStrata
import Desingularization.SemistableReduction.SncBlowups.GoodSncLociIdeals
import Desingularization.SemistableReduction.SncBlowups.RefinementOfSmallerCodim
import Desingularization.SemistableReduction.SncBlowups.JacobianFailureLocusStable
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionIffCut
import Desingularization.SemistableReduction.SncBlowups.StableSingularLocusIdeal
import Desingularization.SemistableReduction.SncBlowups.ChartsOfGaussPointSupport
import Desingularization.SemistableReduction.SncBlowups.GaussPointClosure
import Desingularization.SemistableReduction.SncBlowups.CubeSystemModels
import Desingularization.SemistableReduction.SncBlowups.CubeChartsUniformization
import Desingularization.SemistableReduction.SncBlowups.LocalPresentationData
import Desingularization.SemistableReduction.SncBlowups.StableIdealOfPreserved
import Desingularization.SemistableReduction.SncBlowups.RegularFromStableModel
import Desingularization.SemistableReduction.SncBlowups.LocalPrincipalizationOrCube
import Desingularization.SemistableReduction.SncBlowups.LocalDominatingModels
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
namespace Desingularization.SemistableReduction.SingularLocusIdeals.StableModels

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem strictlyStableProperties (hKeep : CoeffPreservationProperties k) (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    StrictlyStableProperties k :=
  strictlyStableProperties_of_stableIdealClosureProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hKeep hTor hStableBasics

theorem localizationPreserves (hKeep : CoeffPreservationProperties k) (hLocFacts : Cubes.LocalizationProperties k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : BallFamilies.HasTorusPresentations k) :
    LocalizationPreserves k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.localizationPreserves (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) hTor
    (strictlyStableProperties hKeep hStableBasics hTor) hLocFacts

theorem modelAsFrame (hLocFacts : Cubes.LocalizationProperties k) :
    ModelAsFrame k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.modelAsFrame (k := k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hLocFacts

theorem invariantOpenClosureStable (hLocFacts : Cubes.LocalizationProperties k) (hStableBasics : BallPresentations.StableIdealClosureProperties k) :
    InvariantOpenClosureStable k :=
  invariantOpenClosureStable_of_localizationProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hStableBasics hLocFacts

theorem monomialIdealProperties (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : CoeffPreservationProperties k) :
    MonomialIdealProperties k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.monomialIdealProperties (k := k) hFacts (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hKeep

theorem existsLogResolutionGoodLocus (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hTor : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    ExistsLogResolutionGoodLocus k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsLogResolutionGoodLocus (k := k) hFacts hToricRes hExtUp hChF hKeep hTor (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)

theorem unitRadiusSncOfLocalization (hLocEx : Cubes.ExistsLocalization k) :
    UnitRadiusSncOfLocalization k :=
  unitRadiusSncOfLocalization_of_existsLocalization (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) hLocEx

theorem sncLogCoordIsNormal :
    SncLogCoordIsNormal k :=
  sncLogCoordIsNormal_of_perfectBaseField k

theorem sncLogCoordProperties (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    SncLogCoordProperties k :=
  sncLogCoordProperties_of_isNormal (k := k) (sncLogCoordIsNormal) (BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k) hGoodChart (BirationalAlgebra.LogCharts.LogChartProperties.logChartTaylorExistsUnique k) hMonoForm

theorem stratumClosureProperties (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : BallPresentations.StableIdealClosureProperties k)
    (hTor : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) :
    StratumClosureProperties k :=
  stratumClosureProperties_of_strictlyStableProperties (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (sncLogCoordProperties hGoodChart hMonoForm) (strictlyStableProperties hKeep hStableBasics hTor)

theorem consequencesOfCut (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ConsequencesOfCut k :=
  consequencesOfCut_of_sncLogCoordProperties (k := k) (sncLogCoordProperties hGoodChart hMonoForm)

theorem resolutionFrameOfCutStratum (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : CodimLEOfRestriction k) :
    ResolutionFrameOfCutStratum k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.resolutionFrameOfCutStratum (k := k) (BirationalAlgebra.ChartProperties.trdegResidueEqEffPlusRank k) (consequencesOfCut hGoodChart hMonoForm) hResCod
    (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k)

theorem normalizedClosureProperties :
    NormalizedClosureProperties k :=
  normalizedClosureProperties_of_perfectBaseField (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizationFinite k)

theorem stableIdealsRestrictAndPullBack (hKeep : CoeffPreservationProperties k) (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    StableIdealsRestrictAndPullBack k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.stableIdealsRestrictAndPullBack (k := k) (normalizedClosureProperties) (strictlyStableProperties hKeep hStableBasics hTor) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) hTor hKeep

theorem deltaIdealStableGeneratedByMinors (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k) :
    DeltaIdealStableGeneratedByMinors k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.deltaIdealStableGeneratedByMinors (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (normalizedClosureProperties) hTor hKeep

theorem principalizationCalculus (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) :
    PrincipalizationCalculus k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.principalizationCalculus (k := k) hFacts

theorem existsBlowupPrincipalizesGoodLocus (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) :
    ExistsBlowupPrincipalizesGoodLocus k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsBlowupPrincipalizesGoodLocus (k := k) hFacts

theorem existsStableSncModel (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    ExistsStableSncModel k :=
  existsStableSncModel_of_existsLogResolutionGoodLocus (k := k) hFacts (principalizationCalculus hFacts) (existsBlowupPrincipalizesGoodLocus hFacts)
    (existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (monomialIdealProperties hFacts hKeep) (BirationalAlgebra.ChartProperties.integralClosureEqOfNormEq k)
    (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)

theorem stratumSncForTrace (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    StratumSncForTrace k :=
  stratumSncForTrace_of_sncLogCoordProperties (k := k) (sncLogCoordProperties hGoodChart hMonoForm)

theorem restrictionGoodNearLocus (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    RestrictionGoodNearLocus k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.restrictionGoodNearLocus (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (sncLogCoordProperties hGoodChart hMonoForm) (consequencesOfCut hGoodChart hMonoForm)
    (stratumSncForTrace hGoodChart hMonoForm) (normalizedClosureProperties)

theorem chartBlowupGeneratesClosureIdeal :
    ChartBlowupGeneratesClosureIdeal k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.chartBlowupGeneratesClosureIdeal (k := k)

theorem existsSncLogCoordOfResidue (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ExistsSncLogCoordOfResidue k :=
  existsSncLogCoordOfResidue_of_sncLogCoordProperties (k := k) (sncLogCoordProperties hGoodChart hMonoForm)

theorem normalizedBlowupChartEqAdjoinPow :
    NormalizedBlowupChartEqAdjoinPow k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.normalizedBlowupChartEqAdjoinPow (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (BirationalAlgebra.ChartProperties.normalizationFinite k)

theorem blowup_identification :
    BlowupIdentification k :=
  blowupIdentification (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)

theorem conormalGenOfDeltaPrincipal :
    ConormalGenOfDeltaPrincipal k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.conormalGenOfDeltaPrincipal (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)

theorem affineChart_of_goodChart_of_monomialForm (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ExistsChartBlowupSnc k :=
  existsChartBlowupSnc (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalizationFinite k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (chartBlowupGeneratesClosureIdeal)
    (existsSncLogCoordOfResidue hGoodChart hMonoForm) (normalizedBlowupChartEqAdjoinPow) (blowup_identification) (conormalGenOfDeltaPrincipal)
    (sncLogCoordProperties hGoodChart hMonoForm) (consequencesOfCut hGoodChart hMonoForm)

theorem sncOfFiniteCoverBlowup (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    SncOfFiniteCoverBlowup k :=
  localGeneration_of_integralClosure (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (normalizedClosureProperties) (affineChart_of_goodChart_of_monomialForm hGoodChart hMonoForm)

theorem existsStableIdealSncNearClosure (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    ExistsStableIdealSncNearClosure k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsStableIdealSncNearClosure (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) hFacts.so hRestrictEx (resolutionFrameOfCutStratum hGoodChart hMonoForm hResCod)
    (stableIdealsRestrictAndPullBack hKeep hStableBasics hTor) (deltaIdealStableGeneratedByMinors hKeep hTor)
    (existsStableSncModel hChF hExtUp hFacts hKeep hTor hToricRes) (restrictionGoodNearLocus hGoodChart hMonoForm)
    (sncOfFiniteCoverBlowup hGoodChart hMonoForm) (strictlyStableProperties hKeep hStableBasics hTor)
    (consequencesOfCut hGoodChart hMonoForm) (monomialIdealProperties hFacts hKeep)

theorem existsBlowupSncAtNextStratum (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : Cubes.ExistsLocalization k) (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k) (hStableBasics : BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    ExistsBlowupSncAtNextStratum k :=
  existsBlowupSncAtNextStratum_of_perfectBaseField (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.integralClosureAxioms k) (BirationalAlgebra.ChartProperties.gradingProperties k) hFacts.so
    (strictlyStableProperties hKeep hStableBasics hTor) hLocEx hLocFacts
    (localizationPreserves hKeep hLocFacts hStableBasics hTor) (modelAsFrame hLocFacts)
    (invariantOpenClosureStable hLocFacts hStableBasics) (monomialIdealProperties hFacts hKeep)
    (existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (unitRadiusSncOfLocalization hLocEx)
    (stratumClosureProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (existsStableIdealSncNearClosure hChF hExtUp hFacts hGoodChart hKeep hMonoForm hResCod hRestrictEx hStableBasics
      hTor hToricRes)

theorem boundaryStrataProperties (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    BoundaryStrataProperties k :=
  boundaryStrataProperties_of_krullProperty (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.krullProperty k)
    (sncLogCoordProperties hGoodChart hMonoForm) (strictlyStableProperties hKeep hStableBasics hTor)

theorem existsBlowupSncAboveStrata (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : ExistsLocalization k) (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k) (hStableBasics : BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    ExistsBlowupSncAboveStrata k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsBlowupSncAboveStrata (k := k)
    (existsBlowupSncAtNextStratum hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (boundaryStrataProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (localizationPreserves hKeep hLocFacts hStableBasics hTor) (modelAsFrame hLocFacts) hFacts.so hLocEx
    (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k)

theorem goodSncLociStableIdeals (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodInv : BallFamilies.GoodLocusInvariant k) :
    GoodSncLociStableIdeals k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.goodSncLociStableIdeals (k := k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hFacts.go hGoodInv

theorem existsRefinementOfSmallerCodim (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k) (hLocEx : Cubes.ExistsLocalization k)
    (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hResCod : CodimLEOfRestriction k)
    (hRestrictEx : ExistsRestrictionToClosure k) (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    Cubes.ExistsRefinementOfSmallerCodim k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.existsRefinementOfSmallerCodim (k := k)
    (existsBlowupSncAboveStrata hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes) (existsBlowupPrincipalizesGoodLocus hFacts) (principalizationCalculus hFacts)
    (goodSncLociStableIdeals hFacts hGoodInv) (boundaryStrataProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (stratumClosureProperties hGoodChart hKeep hMonoForm hStableBasics hTor)
    (localizationPreserves hKeep hLocFacts hStableBasics hTor) (modelAsFrame hLocFacts)
    (sncLogCoordProperties hGoodChart hMonoForm) hLocEx hFacts.so (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.tubeTopology k)

theorem jacobianFailureLocusIsStable :
    JacobianFailureLocusIsStable k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.jacobianFailureLocusIsStable (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)

theorem jacobianCriterionIffCut (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) :
    JacobianCriterionIffCut k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.jacobianCriterionIffCut (k := k) (sncLogCoordProperties hGoodChart hMonoForm) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)

theorem existsStableSingularLocusIdeal (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hKeep : CoeffPreservationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hStableBasics : BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) :
    ExistsStableSingularLocusIdeal k :=
  existsStableSingularLocusIdeal_of_jacobianFailureLocusIsStable (k := k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.closureExtensionProperties k)
    (sncLogCoordProperties hGoodChart hMonoForm) (jacobianFailureLocusIsStable) (jacobianCriterionIffCut hGoodChart hMonoForm)
    (strictlyStableProperties hKeep hStableBasics hTor) (monomialIdealProperties hFacts hKeep)

theorem chartsOfGaussPointSupport (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hKeep : CoeffPreservationProperties k)
    (hLocEx : Cubes.ExistsLocalization k) (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k) (hStableBasics : BallPresentations.StableIdealClosureProperties k)
    (hTor : HasTorusPresentations k) (hToricRes : BallPresentations.ToricResolution k) :
    ChartsOfGaussPointSupport k :=
  chartsOfGaussPointSupport_of_logResolution (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.tubeTopology k)
    (existsStableSingularLocusIdeal hFacts hGoodChart hKeep hMonoForm hStableBasics hTor)
    (existsStableIdealSncNearClosure hChF hExtUp hFacts hGoodChart hKeep hMonoForm hResCod hRestrictEx hStableBasics
      hTor hToricRes)
    (localizationPreserves hKeep hLocFacts hStableBasics hTor) (modelAsFrame hLocFacts)
    (invariantOpenClosureStable hLocFacts hStableBasics) (existsLogResolutionGoodLocus hChF hExtUp hFacts hKeep hTor hToricRes)
    (strictlyStableProperties hKeep hStableBasics hTor) (principalizationCalculus hFacts) hFacts.so hLocEx hLocFacts

theorem gaussPointMemClass (hGamF : BallFamilies.GaussPointGenerizationProperties k) (hKeep : CoeffPreservationProperties k) (hGaussPointUnique : BallPresentations.GaussPointUnique k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hTor : HasTorusPresentations k) :
    GaussPointMemClass k :=
  gaussPointClosure_isStable (k := k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) hGaussPointUnique hStableBasics hGamF
    (strictlyStableProperties hKeep hStableBasics hTor)

theorem existsModelNearClassOfCube (hCalc : NormCalculus k) (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : CubeTorusBallProperties k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k) (hFoundational : LocalAlgebraInputs k) (hLocEx : Cubes.ExistsLocalization k)
    (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : Cubes.ExistsPatchOnSliceForAllFrames k) (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hSysEx : Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    ExistsModelNearClassOfCube k :=
  existsModelNearClassOfCube_of_existsCubeSystem (k := k) hFoundational hFamL hCalc hSysEx hPSliceAll
    (existsRefinementOfSmallerCodim hChF hExtUp hFacts hGoodChart hGoodInv hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)

theorem allChartsOfCubeLocalUniformization (hCalc : NormCalculus k) (hChF : Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties k) (hExtUp : Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : CubeTorusBallProperties k) (hGamF : BallFamilies.GaussPointGenerizationProperties k)
    (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hGoodInv : BallFamilies.GoodLocusInvariant k) (hKeep : CoeffPreservationProperties k)
    (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hFoundational : LocalAlgebraInputs k) (hLocEx : Cubes.ExistsLocalization k)
    (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : Cubes.ExistsPatchOnSliceForAllFrames k) (hResCod : CodimLEOfRestriction k) (hRestrictEx : ExistsRestrictionToClosure k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hSysEx : Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hToricRes : BallPresentations.ToricResolution k) :
    AllChartsOfCubeLocalUniformization k :=
  allChartsOfCubeLocalUniformization_of_existsModelNearClassOfCube (k := k)
    (existsRefinementOfSmallerCodim hChF hExtUp hFacts hGoodChart hGoodInv hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (chartsOfGaussPointSupport hChF hExtUp hFacts hGoodChart hKeep hLocEx hLocFacts hMonoForm hResCod
      hRestrictEx hStableBasics hTor hToricRes)
    (gaussPointMemClass hGamF hKeep hGaussPointUnique hStableBasics hTor) (goodSncLociStableIdeals hFacts hGoodInv)
    (modelAsFrame hLocFacts) (principalizationCalculus hFacts) (localizationPreserves hKeep hLocFacts hStableBasics hTor)
    hFacts.so hLocEx (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.normalizedBlowupProperties k)
    (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)
    (existsModelNearClassOfCube hCalc hChF hExtUp hFacts hFamL hGoodChart hGoodInv hKeep hFoundational hLocEx hLocFacts
      hMonoForm hPSliceAll hResCod hRestrictEx hStableBasics hSysEx hTor hToricRes)

theorem centeredPointDataAtGaussPoint (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hChF : PresentationChainWordProperties k) (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) (hGaussPointUnique : GaussPointUnique k) :
    CubeTranslations.CentredPointDataAtGaussPoint k :=
  localPresentationDataAt (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (BirationalAlgebra.ChartProperties.valuationPointAxioms k) hChF hGaussPointUnique hWeightedBoundProperties hAlgW

theorem stableIdealOfPreservedIdeal (hChF : PresentationChainWordProperties k) (hChainLifts' : ChainLiftsToBlowupOpen k) (hExtUp : ExtendStrictlyStableIdeal k)
    (hStableIdealSheaf : StableIdealSheafProperties k) :
    CubeTranslations.StableIdealOfPreservedIdeal k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.stableIdealOfPreservedIdeal (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.closureExtensionProperties k) hChF hStableIdealSheaf hChainLifts' hExtUp

theorem keptRegularComesFromStableModel (hChF : PresentationChainWordProperties k) (hChainLifts' : ChainLiftsToBlowupOpen k) (hExtUp : ExtendStrictlyStableIdeal k)
    (hLocBlow : ChartComesFromInvariantBlowup k) (hRegSnc : RegularChartLogCoordCorrespondence k) (hStableIdealSheaf : StableIdealSheafProperties k) :
    KeptRegularComesFromStableModel k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.keptRegularComesFromStableModel (k := k) (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k)
    hChF hLocBlow (stableIdealOfPreservedIdeal hChF hChainLifts' hExtUp hStableIdealSheaf) hRegSnc

theorem localPrincipalizationOrCube (n : ℕ) (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hChF : PresentationChainWordProperties k) (hChainLifts' : ChainLiftsToBlowupOpen k)
    (hCubeCen : CentersOnCubesAndBlowups k) (hExtUp : ExtendStrictlyStableIdeal k) (hFamL : CubeTorusBallProperties k) (hGExtF : GaussExtensionProperties k)
    (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) (hGamF : GaussPointGenerizationProperties k) (hGaussCube : CubeGaussPoints k) (hKUpStab3 : ExistsStableChartAtMultiGaussExtension k n)
    (hGaussPointUnique : GaussPointUnique k) (hGaussPointSeparation : BallPresentations.GaussPointSeparation k) (hLocBlow : ChartComesFromInvariantBlowup k)
    (hRegSnc : RegularChartLogCoordCorrespondence k) (hRhoF : RhoCriteria k) (hStableIdealSheaf : StableIdealSheafProperties k) (hTorCar3 : TorusCarriedAndCubeTorusOfVariables k)
    (hTorSplit : TorusSplitsAlongWeightBasis k) :
    LocalPrincipalizationOrCube k n :=
  Desingularization.SemistableReduction.SingularLocusIdeals.localPrincipalizationOrCube (k := k) n (BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (BirationalAlgebra.ChartProperties.idealSheafAxioms k) (BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (BirationalAlgebra.ChartProperties.valuationPointAxioms k)
    (BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties k) (BirationalAlgebra.ChartProperties.normalVarietyProperties k) hGaussPointUnique hGaussPointSeparation hGamF hChF hChainLifts'
    (centeredPointDataAtGaussPoint hAlgW hChF hWeightedBoundProperties hGaussPointUnique) hTorSplit hKUpStab3 hTorCar3
    (keptRegularComesFromStableModel hChF hChainLifts' hExtUp hLocBlow hRegSnc hStableIdealSheaf) hGExtF hGaussCube hCubeCen
    hRhoF hFamL

theorem hasLocalDominatingModelsUpToDim (n : ℕ) (hAlgW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) (hCalc : NormCalculus k) (hChF : PresentationChainWordProperties k)
    (hChainLifts' : ChainLiftsToBlowupOpen k) (hCubeCen : CentersOnCubesAndBlowups k) (hExtUp : ExtendStrictlyStableIdeal k)
    (hFacts : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hFamL : CubeTorusBallProperties k) (hGExtF : GaussExtensionProperties k) (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k)
    (hGamF : GaussPointGenerizationProperties k) (hGaussCube : CubeGaussPoints k) (hGoodChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hGoodInv : BallFamilies.GoodLocusInvariant k) (hKUpStab3 : ExistsStableChartAtMultiGaussExtension k n) (hKeep : CoeffPreservationProperties k)
    (hGaussPointUnique : GaussPointUnique k) (hGaussPointSeparation : BallPresentations.GaussPointSeparation k) (hFoundational : LocalAlgebraInputs k) (hLocBlow : ChartComesFromInvariantBlowup k)
    (hLocEx : Cubes.ExistsLocalization k) (hLocFacts : Cubes.LocalizationProperties k) (hMonoForm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hPSliceAll : Cubes.ExistsPatchOnSliceForAllFrames k) (hRegSnc : RegularChartLogCoordCorrespondence k) (hResCod : CodimLEOfRestriction k)
    (hRestrictEx : ExistsRestrictionToClosure k) (hRhoF : RhoCriteria k) (hStableIdealSheaf : StableIdealSheafProperties k)
    (hStableBasics : BallPresentations.StableIdealClosureProperties k) (hSysEx : Cubes.ExistsCubeSystem k) (hTor : HasTorusPresentations k)
    (hTorCar3 : TorusCarriedAndCubeTorusOfVariables k) (hTorSplit : TorusSplitsAlongWeightBasis k) (hToricRes : BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.Cubes.HasLocalDominatingModelsUpToDim k n :=
  hasLocalDominatingModelsUpToDim_of_allChartsOfCube (k := k) n
    (allChartsOfCubeLocalUniformization hCalc hChF hExtUp hFacts hFamL hGamF hGoodChart hGoodInv hKeep hGaussPointUnique hFoundational
      hLocEx hLocFacts hMonoForm hPSliceAll hResCod hRestrictEx hStableBasics hSysEx hTor
      hToricRes)
    (localPrincipalizationOrCube n hAlgW hChF hChainLifts' hCubeCen hExtUp hFamL hGExtF hWeightedBoundProperties hGamF hGaussCube
      hKUpStab3 hGaussPointUnique hGaussPointSeparation hLocBlow hRegSnc hRhoF hStableIdealSheaf hTorCar3 hTorSplit)

end Desingularization.SemistableReduction.SingularLocusIdeals.StableModels
