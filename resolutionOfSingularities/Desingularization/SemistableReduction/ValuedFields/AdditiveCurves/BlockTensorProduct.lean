import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientSpaces
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k]

theorem isTensorProduct_of_block (hT : AmbientSpaces k fun Ω _ _ w => Thin k Ω w)
    (hS : AmbientSpaces k fun Ω _ _ w => Slice k Ω w) (hO : PolynomialOver k) (hB : Block k) (n : ℕ) :
    AmbientSpaces k fun Ω _ _ w => LocalUniformization.TowerLocalUniformization k Ω w n := by
  intro Ω _ _ _ w K hK _ hc
  by_cases ht : IsBroad k (restrict w K)
  · exact hS Ω w K hK ht (hO _ _ hK (hB _ _ hK ht hc))
  · exact hT Ω w K hK ht

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
