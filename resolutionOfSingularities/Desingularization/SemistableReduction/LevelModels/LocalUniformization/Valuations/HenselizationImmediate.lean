import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.NewtonPolygon
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations

theorem henselizationIsImmediateField_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsAdmissibleBase k Ω w) : HenselizationIsImmediateField k Ω w :=
  HenselizationField.henselizationIsImmediateField w

theorem newtonPolygonRootCount_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsAdmissibleBase k Ω w) : NewtonPolygonRootCount Ω w :=
  HenselizationField.newtonPolygonRootCount w

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
