import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] (p : ℕ)

structure Frame {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K)
    (s : ℕ) : Prop where
  vff : IsValuedFunctionFieldOverGround k v
  thick : IsBroad k v
  sep : IsSeparatingBasis k t
  gr : gradedBasis v p t s
  le : s ≤ n

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
