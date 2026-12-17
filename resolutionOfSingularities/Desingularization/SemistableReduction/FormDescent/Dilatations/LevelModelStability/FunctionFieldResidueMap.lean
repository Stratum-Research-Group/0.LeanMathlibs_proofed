import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFunctionField
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization

universe u

theorem existsFunctionFieldResidueMap {kk : Type u} [Field kk] (g : RankOneBase kk) : ExistsFunctionFieldResidueMap g := by
  intro A ξ hξ h1
  have hU := isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hξ h1
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, hA₀, p, hp, rfl⟩ := hξ'
  exact exists_residueMap_funField_of_isUnitIn_uniformizer hp (hch A₀ hA₀).1 hU

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
