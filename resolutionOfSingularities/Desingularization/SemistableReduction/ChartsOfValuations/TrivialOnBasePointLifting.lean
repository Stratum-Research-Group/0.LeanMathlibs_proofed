import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ChartPointLifting
import Desingularization.SemistableReduction.ChartsOfValuations.NearPointLift
import Desingularization.SemistableReduction.AbhyankarInequality.MultivariateHensel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chartPointLifting_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartPointLifting k Ω w :=
  chartPointLifting_of_newtonHenselSquareSystem hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (dualDerivationsExistUnique_of_isTrivialOnBase hw) (chartMonomialProperties_of_isTrivialOnBase hw) (existsUniquePointOfCoordinates_of_isTrivialOnBase hw)
    fun _ _ _ _ v hv => ImmediateExtensions.newtonHenselSquareSystem_of_isTrivialOnBase hv (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hv)

theorem existsLiftOfNearPoint_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsLiftOfNearPoint k Ω w :=
  existsLiftOfNearPoint_of_chartPointLifting hw (chartPointLifting_of_isTrivialOnBase hw) (lipschitzOfNear_of_isTrivialOnBase hw) (logJacobianExistsUniqueMul_of_isTrivialOnBase hw)

end Desingularization.SemistableReduction.Charts.TrivialOnBase
