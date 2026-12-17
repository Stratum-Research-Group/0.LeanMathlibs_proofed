import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelSubrings

theorem isLargeExtension_of_isAmbientField {kk : Type u} [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (h : IsAmbientField g Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension g.Eb Ω where
  ground := by
    have e : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap g.Eb Ω) = g.vE :=
      Valuation.ext fun c => NNReal.eq (h.compat c)
    rw [e]
    exact g.ground
  ext := h.ext
  gauss := h.gauss

end Desingularization.SemistableReduction.LevelSubrings
