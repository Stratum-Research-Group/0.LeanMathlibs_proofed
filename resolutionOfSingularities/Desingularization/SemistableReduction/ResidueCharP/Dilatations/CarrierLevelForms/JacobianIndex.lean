import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormSpace
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Mathlib
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem essPoint_and_isLocal_of_mem_variety {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType R ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := hX
  rw [hW] at hR
  obtain ⟨A₀, hA₀, hRA₀⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨⟨A₀, (hch A₀ hA₀).1, (hch A₀ hA₀).2.1, hRA₀⟩, (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA₀).1⟩
end

end Desingularization.SemistableReduction.LevelIdeals
