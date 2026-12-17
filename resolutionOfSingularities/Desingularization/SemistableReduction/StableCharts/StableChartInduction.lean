import Desingularization.SemistableReduction.StableCharts.FlowStabilizationCorankZero
import Desingularization.SemistableReduction.StableCharts.ScaledCoefficientStability
import Desingularization.SemistableReduction.StableCharts.FormalFlowRadius
import Desingularization.SemistableReduction.StableCharts.DerivationValuationChart
import Desingularization.SemistableReduction.StableCharts.RescaledExpansionPrincipalUnits
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.StabilityCriteria
import Desingularization.SemistableReduction.StableCharts.TorusInvariantMonomialization
import Desingularization.SemistableReduction.StableCharts.FlowStabilizationAllCoranks
import Desingularization.SemistableReduction.StableCharts.CoordinateTranslationData
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.SemistableReduction.StableCharts.FormalFlowGaussExtension
import Desingularization.SemistableReduction.StableCharts.CoordinateTranslationAlgClosed
import Desingularization.SemistableReduction.EquivariantFamilies.FamilyGaussExtension
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.SemistableReduction.PolydiscInvariance.StableChartDescent
universe u

namespace Desingularization.SemistableReduction.FormalFlows

theorem flowStabilizationCorankZeroHahn : FlowStabilizationCorankZeroHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  exact flowStabilizationCorankZero k _ (formalFlowRadiusProperties k _ (existsChartExpNegEpsOneOfNotPosCorank k _)) (scaledCoeffsInChartOfStable_of_isUltrametricDist k _) hasUnitScaledCoeffOfMonomialWitness
    (NormValuationDescent.existsStableToricRefinement_normValuation hw) (stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw) (torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw)

def StableChartAdaptedToAxesOfInduction : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ [Fact p.Prime] [CharP k p], LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  FlowStabilizationAllCoranks k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ExistsTranslationDatumOfCoordinateTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxes k (Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem existsStableChartAdaptedToAxes_of_corankSucc_of_induction (hStep : FlowStabilizationCorankSuccHahn.{u}) (hStableChartOfInduction : StableChartAdaptedToAxesOfInduction.{u}) : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact hStableChartOfInduction k κ p hrk hB (flowStabilizationAllCoranks_realHahnSeries flowStabilizationCorankZeroHahn hStep k κ p hrk) (formalFlowRadiusProperties k _ (existsChartExpNegEpsOneOfNotPosCorank k _))
    (Desingularization.SemistableReduction.EquivariantActions.familiesExtendToGaussExtensions k _) (formalFlowExtendsToGauss k _) (existsTranslationDatumOfCoordinateTranslation_of_isAlgClosed k _)

end Desingularization.SemistableReduction.FormalFlows
