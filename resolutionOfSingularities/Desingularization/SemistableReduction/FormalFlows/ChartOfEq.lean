import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.StableCharts.ChartCastCongruence
import Desingularization.SemistableReduction.StableCharts.ChartOfEquality
import Desingularization.SemistableReduction.StableCharts.DeformationMap
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum
namespace ScaledCoefficientCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem reflTransGen_isToricRefinement_chartOfEq {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) {C C' : MonomialChart (normValuation Ω) F₁}
    (hc : Relation.ReflTransGen IsToricRefinement C C') :
    Relation.ReflTransGen IsToricRefinement (FlowStabilizationCorankSucc.chartOfEq h C) (FlowStabilizationCorankSucc.chartOfEq h C') := by
  rw [FlowStabilizationCorankSucc.chartOfEq_def, FlowStabilizationCorankSucc.chartOfEq_def]
  subst h
  exact hc

theorem subst_eq_chartOfEq {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) (C : MonomialChart (normValuation Ω) F₁) :
    h ▸ C = FlowStabilizationCorankSucc.chartOfEq h C := by
  rw [FlowStabilizationCorankSucc.chartOfEq_def]

end ScaledCoefficientCharts
end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
