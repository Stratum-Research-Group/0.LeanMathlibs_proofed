import Desingularization.WeakFactorization.ToricTowers.HypothesisStep
import Desingularization.WeakFactorization.ToricTowers.SumIdealStep
import Desingularization.WeakFactorization.ToricTowers.HypothesisAdvances
import Desingularization.WeakFactorization.ToricTowers.InitialInvariant
import Desingularization.WeakFactorization.ToricTowers.SpanRadical.SpanRadical
import Desingularization.WeakFactorization.ToricTowers.Lifts
import Desingularization.WeakFactorization.ToricBasisUpdate.InvariantStep
import Desingularization.WeakFactorization.ToricTowers.Persistence.Persistence
import Desingularization.WeakFactorization.ToricTowers.PresentationOfTest
import Desingularization.WeakFactorization.TorusChart.FirstBlowupChartIdeal
import Desingularization.WeakFactorization.LeadingMonomials.LeadingMonomialStage
import Desingularization.WeakFactorization.TorusChart.LastHypothesisStep
import Desingularization.WeakFactorization.ToricTowers.LeadingMonomialStage
import Desingularization.WeakFactorization.ToricTowers.KeyStage
import Desingularization.WeakFactorization.ToricTowers.AlphaStage
import Desingularization.WeakFactorization.ToricTowers.OffStage
import Desingularization.WeakFactorization.ToricTowers.MonomialSpan.MonomialSpan
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.WeakFactorization.WallCharts.LocalWallIdeals
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
import Desingularization.WeakFactorization.ToricTowers.FinishingStage
import Desingularization.WeakFactorization.ToricTowers.GradedIdealSheaves
import Desingularization.WeakFactorization.ToricTowers.WeightIdeal.Anchors
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.PerfectField
import Desingularization.WeakFactorization.ToricTowers.TowerWeightIdeal
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LinksToPrincipalization
import Desingularization.WeakFactorization.MonomialTowers.SumPrincipalizationFromCharts
import Desingularization.WeakFactorization.LogChartChanges.AfterCoordinateBlowup
import Desingularization.WeakFactorization.MonomialTowers.Assembly.PrincipalizingTower
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

theorem principalization_lemma_of_variant (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (h : MonomialTowers.MonomializationTower' k) : MonomialTowers.MonomializationTower k := by
  intro K _ _ X π II hX hI hM
  obtain ⟨T, hOff, hCo, hLast⟩ := h K X π II hX hI hM
  exact ⟨T, hOff, MonomialTowers.TowerComposition.coordinated_of_coordinated' T hCo, hLast⟩

variable (k : Type u) [Field k] [PerfectField k]

theorem hypothesis_step_of_lemmas (hLP' : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.MonomializationTower' k)
    (hII : GradedIdealIsIdealSheaf k) (hJI : TowerWeightIdealIsIdealSheaf k) (hIO : WeightIdealsTrivialAwayFromBase k) :
    LevelStep' k := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hChart := WallCharts.ToricLogCharts.toric_chart_of_isChartAt k
  have hLocal := WallCharts.wall_ideal_local_toric k
  have hPerm := LogChartChanges.snc_normalizedBlowup_of_permissible k
  have hPrin : PrincipalizationStep k :=
    principalization_step_of_stages k (principalization_lemma_of_variant k hLP') hPerm
      (TorusChart.invariant_step k) (hypotheses_persist k) (kappa_lifts k) (coefficientFamilyLift k)
      (logMonomialLift k) hChart (leading_monomial_stage_of_ideal_generation k hII)
      (key_stage_of_key_lemma k (key_lemma_at_points k)) (off_stage k) (finishing_stage_lift k) hIO
  have hSum : SumIdealStep k :=
    sum_ideal_step_of_stages k
      (MonomialTowers.monomial_sum_principalization_of_charts k hPerm
        (LogChartChanges.exists_log_coordinates_after_coordinate_blowup k))
      hPerm (TorusChart.invariant_step k) (hypotheses_persist k) (kappa_lifts k) (coefficientFamilyLift k)
      (logMonomialLift k) hChart hJI (tower_weight_ideal_principal_monomial_of k hLocal hChart)
      (alpha_stage k) (off_stage k) (finishing_stage_lift k) (sum_principalization k)
  have hInit : InitialInvariant k :=
    initial_invariant_of_stages k (TorusChart.chart_ideal_of_first_blowup k)
      (TorusChart.leading_monomials_stage k) hChart
  have hAdv : HypothesisAdvances k :=
    hypothesis_advances_of_stages k (TorusChart.last_hypothesis_step k) hChart hLocal
      (dominated_point_unique k)
  exact hypothesis_step_of_stages k hInit hPrin hSum hAdv

theorem hypothesis_step_of_reductions (hRM : haveI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDropsAfterBlowup k) (hII : GradedIdealIsIdealSheaf k)
    (hJW : TowerWeightIdealIsIdealSheaf k) (hIO : WeightIdealsTrivialAwayFromBase k) : LevelStep' k := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  exact hypothesis_step_of_lemmas k
    (MonomialTowers.Assembly.exists_principalizing_tower_of_multiplicity_drop k hRM) hII hJW hIO

theorem hypothesis_step_of_tower_weight (hRM : haveI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDropsAfterBlowup k)
    (hJW : TowerWeightIdealIsIdealSheaf k) : LevelStep' k := by
  exact hypothesis_step_of_reductions k hRM (graded_ideal_is_ideal_sheaf k) hJW
    (weight_ideals_trivial_away_from_base_of k (WallCharts.ToricLogCharts.toric_chart_of_isChartAt k))

theorem hypothesis_step_of_tower_weight_ideal (hJW : TowerWeightIdealIsIdealSheaf k) : LevelStep' k := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  exact hypothesis_step_of_tower_weight k
    (Principalization.OrderReduction.CenterBlowup.InvariantDrop.invariant_drops_after_blowup_of_perfect k) hJW

theorem hypothesis_step : LevelStep' k := by
  exact hypothesis_step_of_tower_weight_ideal k (tower_weight_ideal_is_ideal_sheaf k)

end Desingularization.WeakFactorization.ToricTowers
