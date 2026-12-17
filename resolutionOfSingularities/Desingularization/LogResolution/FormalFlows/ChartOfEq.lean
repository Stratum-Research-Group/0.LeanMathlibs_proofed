import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.StableChartRefinement.ChartCast
import Desingularization.LogResolution.StableChartRefinement.ChartTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.TranslationSeries
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace ScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem reflTransGen_isToricRefinement_chartOfEq {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) {C C' : ValuationChart (normValuation Ω) F₁}
    (hc : Relation.ReflTransGen IsToricRefinement C C') :
    Relation.ReflTransGen IsToricRefinement (StabilizingChartTheoremCorankSucc.chartOfEq h C) (StabilizingChartTheoremCorankSucc.chartOfEq h C') := by
  rw [StabilizingChartTheoremCorankSucc.chartOfEq_def, StabilizingChartTheoremCorankSucc.chartOfEq_def]
  subst h
  exact hc

theorem eqRec_eq_chartOfEq {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) :
    h ▸ C = StabilizingChartTheoremCorankSucc.chartOfEq h C := by
  rw [StabilizingChartTheoremCorankSucc.chartOfEq_def]

end ScaledCoefficients
end PushedRefinement
end Desingularization.LogResolution.PushedBall
