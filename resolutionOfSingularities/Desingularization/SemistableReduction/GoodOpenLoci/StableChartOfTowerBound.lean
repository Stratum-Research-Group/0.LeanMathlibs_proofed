import Desingularization.SemistableReduction.GoodOpenLoci.FlowStabilizationCorankSucc
import Desingularization.SemistableReduction.GoodOpenLoci.CorankInductionChart
import Desingularization.SemistableReduction.StableCharts.DescentChartOfGaussBallTheta
import Desingularization.SemistableReduction.StableCharts.StableChartAdaptedToAxesCorank
import Desingularization.SemistableReduction.PushedTowers.PushedFieldCoordinates
import Desingularization.SemistableReduction.PushedTowers.TorusStableLaterVariables
import Desingularization.SemistableReduction.FormalFlows.InductionDatumAtPushedValuation
import Desingularization.SemistableReduction.PushedTowers.LaterInductionDatumOfTorusStability
import Desingularization.SemistableReduction.EquivariantFamilies.MapsIntoGaussBall
import Desingularization.SemistableReduction.EquivariantFamilies.IntegrallyClosedEnvelopeExistence
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentation
import Desingularization.SemistableReduction.EquivariantFamilies.IntegrallyClosedEnvelope
import Desingularization.SemistableReduction.SpecializationMaps.ThetaMapsOntoGaussBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords
namespace FlowStabilization
open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.FormalFlows.ChartOfCorankInduction

theorem existsStableChart_of_corankInduction_of_towerBound (hExistsChartOfCorankInduction : ExistsChartOfCorankInduction.{u})
    (hUnderStandingHypotheses : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsInductionDatumAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hLM : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLaterInductionDatum k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hB : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsIntoGaussBall (X := X) (Y := Y))
    (hB' : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsOntoGaussBall (X := X) (Y := Y))
    (hTow : ExistsTowerWithRadiusBound.{u}) : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u} :=
  existsStableChartAdaptedToAxes_of_corankSucc (flowStabilizationCorankSuccHahn_of_chartOfCorankInduction hExistsChartOfCorankInduction hUnderStandingHypotheses hLM (DescentChart.existsDescentChartOfLaterExtension_of_thetaMapsGaussBall hB hB') hTow)

theorem underStandingHypotheses_existsDatumAtPushedValuation : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsInductionDatumAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := largeAndComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  have hAF : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowRadiusProperties k _ (existsChartExpNegEpsOneOfNotPosCorank k _)
  have hFormalFlowExtendsToGauss : FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowExtendsToGauss k _
  exact @existsInductionDatumAtPushedValuation_of_torus_and_series k _ _ _ _ _ (pushedFieldCoordinatesAndTori_of_torusInvariant (torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw)) (existsTorusOfPushedParameter k _)
    (existsTransportedSeriesDatum_of_formalFlow k _ hFormalFlowExtendsToGauss (coordinateFamilyTransport k _) hAF) (familiesExtendToGaussExtensions k _) hFormalFlowExtendsToGauss hAF

theorem underStandingHypotheses_existsLaterInductionDatum : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLaterInductionDatum k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := largeAndComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  exact @existsLaterInductionDatum_of_torusStableOfLaterVariables k _ _ _ _ _ (torusStableOfLaterVariables k _ (stableAtOfTorusComposite k _) (stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw) (familiesExtendToGaussExtensions k _))
    (stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw)

theorem underStandingHypotheses_thetaMapsIntoGaussBall : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsIntoGaussBall (X := X) (Y := Y) := by
  intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ ha
  obtain ⟨hBg, hcomp⟩ := largeAndComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact MapsIntoGaussBall.thetaMapsIntoGaussBall_of_thetaCommutesWithPoint ha henselianFunctionOfMemHenselization existsHomOfHenselianRepresentation IntegrallyClosedEnvelope.existsIntegrallyClosedEnvelope
    (EquivariantActions.thetaCommutesWithPoint_of_henselianValuesMemHenselization (henselianValuesMemHenselization_of_isAlgClosed (TowerExtensions.ChartSubring.normValuation_algebraMap_eq_one hBg)))

theorem underStandingHypotheses_thetaMapsOntoGaussBall : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsOntoGaussBall (X := X) (Y := Y) := by
  intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ ha
  obtain ⟨hBg, hcomp⟩ := largeAndComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact GaussBallOntoCharts.thetaMapsOntoGaussBall_of_thetaCommutesWithPoint henselianFunctionOfMemHenselization existsHomOfHenselianRepresentation
    (MapsIntoGaussBall.targetMemInverseDomain_of_existsIntegrallyClosedEnvelope henselianFunctionOfMemHenselization existsHomOfHenselianRepresentation IntegrallyClosedEnvelope.existsIntegrallyClosedEnvelope)
    (EquivariantActions.thetaCommutesWithPoint_of_henselianValuesMemHenselization (henselianValuesMemHenselization_of_isAlgClosed (TowerExtensions.ChartSubring.normValuation_algebraMap_eq_one hBg))) ha

theorem existsStableChart_of_existsTowerWithRadiusBound (hTow : ExistsTowerWithRadiusBound.{u}) : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u} :=
  existsStableChart_of_corankInduction_of_towerBound existsChartOfCorankInduction underStandingHypotheses_existsDatumAtPushedValuation underStandingHypotheses_existsLaterInductionDatum underStandingHypotheses_thetaMapsIntoGaussBall underStandingHypotheses_thetaMapsOntoGaussBall hTow

end FlowStabilization
end Desingularization.SemistableReduction.FormalFlows
