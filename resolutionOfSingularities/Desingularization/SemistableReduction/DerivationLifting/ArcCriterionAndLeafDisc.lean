import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.FormalFlowAndFiberProperties
import Desingularization.SemistableReduction.DerivationLifting.WoundDatumDichotomy
import Desingularization.SemistableReduction.DerivationLifting.UniversalArtinSchreierSolution
import Desingularization.SemistableReduction.PthRootSeries.LeafDiscExistence
import Desingularization.SemistableReduction.PthRootSeries.ArcCriterion
import Desingularization.SemistableReduction.PthRootSeries.NormBoundedAway
import Desingularization.SemistableReduction.AdditivePolynomials.RescaledUltralimit
import Desingularization.SemistableReduction.LevelSubgroups.PolynomialActionOfDeckGroup
import Desingularization.SemistableReduction.OrthonormalFrames.TensorIsometry
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.Ultralimits Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem leafDiscExists : LeafDiscExists k p :=
  leafDiscExists_of_universalSolution_of_towerProperties artinSchreierUniversalSolutionRecentred_of_infinite_perfect (Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.towerProperties p)

theorem arcCriterion (hR : IsOverconvergentOfGaussPointLift k) : ArcCriterion k p :=
  arcCriterion_of_infinite_perfect (normBoundedAway_of_isOverconvergentOfGaussPointLift (p := p) hR AdditivePolynomials.existsRescaledUltralimit (existsBigExtension k)) (flatBaseMapEtaleInjective k p) (flatQuotientCoordsHomogeneous k p)
    (baseMapHomogeneous k p) (Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.tangentSystemIsFiberSystem k p) (initialCoordsPBasis k p) (toDiscCoordinates k p)

theorem approxSubringWithCurveOfFormalGaFlow : AnalyticFrames.ApproxSubringWithCurveOfFormalGaFlow k p :=
  AnalyticFrames.approxSubringWithCurve_of_flowInvariantsStable (AnalyticFrames.flowInvariantsStable_of_existsResidueTransitionMatrix (AnalyticFrames.PolynomialActionCriteria.existsResidueTransitionMatrix k p)) AnalyticFrames.weightEchelonBasis_triangular_action
    (AnalyticFrames.unwindingFormalOneParameter_of_additiveUnwindingPowerSeries p AnalyticFrames.additiveUnwindingPowerSeries) UniversalPolydiscs.taylorMapUniquenessDisplacement UniversalPolydiscs.existsUniqueTaylorMap

theorem woundDatumDichotomy (hR : IsOverconvergentOfGaussPointLift k) (h3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hH : AffinoidFrames.ExistsHullOver k p) (h4 : AffinoidFrames.ExistsOrthonormalFrameExtending k p)
    (hK : AffinoidFrames.ResidueConstant k p) : AffinoidFrames.WoundDatumDichotomy k p :=
  Desingularization.SemistableReduction.ArtinSchreierDiscs.woundDatumDichotomy (existsLineFlow k p) (startPointExists k p) startPointBaseChange_of_charP (existsGoodFiberSystem_of_leafDiscExists k p (leafDiscExists k p))
    (powerSeriesModelOfVisible k p (AlgClosedValuedFields.AlgClosedValuedFields.existsAlmostOrthogonalPBasis p) (AlgClosedValuedFields.AlgClosedValuedFields.existsTaylorMapWithHasseBound p)) (fiberSystemLifts k p) (woundFiberIndependent k p h3) startPointSeparablyClosed_of_charP
    (tangentSettingAtStartExists k p h4) (formalGaFlowExists k p h4 (arcCriterion k p hR)) (fiberCoordsDescend k p) contractionCoeffNormLt (stateBaseChangeExists k p) hH h4
    (Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.fiberSystemBaseChangeVolume k p) (fiberSystemHomogeneous k p) (AnalyticFrames.PolynomialActionCriteria.existsFrameSettingOfTangentSetting k p) hK AffinoidFrames.tensorIsometric (approxSubringWithCurveOfFormalGaFlow k p)
    (AnalyticFrames.PolynomialActionCriteria.nonemptySettingOfApproxSubringWithCurve k p) (AnalyticFrames.PolynomialActionCriteria.preArcExistsOfBoundedDerivations k p) (AnalyticFrames.PolynomialActionCriteria.polyActOfPreArcLargeResidue k p)

end Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemCriteria
