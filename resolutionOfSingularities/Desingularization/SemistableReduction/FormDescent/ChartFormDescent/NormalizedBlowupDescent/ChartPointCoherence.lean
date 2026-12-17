import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupLevelDescent
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.ChartFormDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ChartPointCoherenceOfCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints g.vE

theorem normalizedBlowupCommutesWithFormDescent_of_idealDescends (hO : ChartPointCoherenceOfCharP.{u}) (hL : CoherentAtEveryLevel.{u}) (hs : ExistsFormModelOfDefinedOverForm.{u}) (h1 : IdealDescends.{u}) (h2 : BlowupCommutesWithDescent.{u}) :
    NormalizedBlowupCommutesWithFormDescent.{u} := by
  intro p _ kk _ _ _ g hR B K _ _ M X 𝔱 _ hX hI hC hV hXl hIl hVl
  have hbO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints g.Eb (hO p kk g hR)
  have hbL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints M.E (hL kk g B M.toDiscreteSubfieldOver)
  obtain ⟨s⟩ := hs kk g B K X M hX hXl
  obtain ⟨s'⟩ := hs kk g B K (normalizedBlowup X 𝔱) M hV hVl
  have hX' : IsSeparatedVariety (M.formSpace X) := formModel_model_eq_formSpace s ▸ s.var
  have hV' : IsSeparatedVariety (M.formSpace (normalizedBlowup X 𝔱)) := formModel_model_eq_formSpace s' ▸ s'.var
  obtain ⟨𝔰, N, hi, hp, hg⟩ := h1 kk g B K M X 𝔱 hbO hbL hX hI hC hXl hIl
  have he := h2 kk g B K M X 𝔱 𝔰 hbO hbL hX hX' hV hXl hIl hVl hg
  exact ⟨𝔰, N, hX', hi, hp, he ▸ hV', he⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
