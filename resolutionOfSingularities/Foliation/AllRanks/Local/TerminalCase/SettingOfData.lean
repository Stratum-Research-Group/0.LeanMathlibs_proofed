import Foliation.AllRanks.Local.TerminalCase.SettingOfDataGraded
import Foliation.AllRanks.Local.TerminalCase.HomogeneousDecompositionOfNormalisation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

theorem validDataHaveGradedBoundary : ValidDataHaveGradedBoundary.{u} := by
  intro k Ω E _ _ _ _ _ _ _ D n ρ hV
  exact ⟨laurentMonomial_linearIndependent_over_K hV, exists_homogeneous_decomposition_boundaryNormalization hV⟩

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem settingExists : ExistsSettingForData (k := k) (Ω := Ω) (E := E) :=
  settingExists_of_validDataHaveGradedBoundary validDataHaveGradedBoundary

end Foliation.AllRanks.Local.TerminalCase
