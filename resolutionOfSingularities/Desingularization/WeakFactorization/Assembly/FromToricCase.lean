import Desingularization.WeakFactorization.Assembly.ChamberChains
import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.WeakFactorization.Gluing.TrivialNormalizedBlowup
import Desingularization.WeakFactorization.Gluing.PullbackUnits
import Desingularization.WeakFactorization.Gluing.RelativeModels
import Desingularization.WeakFactorization.Gluing.SideCanonical
import Desingularization.WeakFactorization.Assembly.WallZigzags
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Assembly
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Gluing

universe u

theorem weak_factorization_of_toric_of (hAB : ∀ (k : Type u) [Field k], Desingularization.WeakFactorization.BirationalCobordism.ChamberFactorization.{u} k)
    (hCM : ChamberResolutionExists'.{u}) (hWt : WeightedModelExists.{u}) (hWDC : WeightedModelDominatesChambers.{u}) (hXM : ChamberResolutionIsModel.{u}) (hWD : DominatesWeightedModel.{u})
    (hXD : ChamberDivisorTrivialAwayFromWall.{u})
    (hTE : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.ToricOutcome.{u} k)
    (hCO : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.CentersOff.{u} k)
    (hST : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.SncOfToric.{u} k)
    (hCK : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToricTowers.GoodChartOfIsChartAt.{u} k)
    (hOC : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToroidalFans.CentersOffComponents.{u} k)
    (hZ : ∀ (k : Type u) [Field k] [PerfectField k], Desingularization.WeakFactorization.ToroidalFans.WallZigzagOfFans'.{u} k)
    (hSch : Desingularization.WeakFactorization.SchemeModels.SpaceToScheme.{u}) : Desingularization.WeakFactorization.WeakFactorizationOfToric.{u} := by
  intro hT
  exact hSch (weakFactorizationOfSpaces_of_chamberChains
    (chamber_chains_exist_of hAB hCM normalized_blowup_eq_self_of_one_mem
      (zigzag_across_wall_of
        (side_canonical_of hTE hCO hST hCK hXD hOC isIdeal_pull_of_over
          one_mem_pull_of_one_mem_pull_pull one_mem_pull_pull_of_one_mem_pull relative_model_of_over)
        hWt hWDC hXM hWD weight_variable_mem_weightRange hZ hT)))

end Desingularization.WeakFactorization.Assembly
