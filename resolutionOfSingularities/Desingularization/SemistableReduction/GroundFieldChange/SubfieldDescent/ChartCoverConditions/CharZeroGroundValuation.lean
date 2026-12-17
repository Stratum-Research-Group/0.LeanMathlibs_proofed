import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupLevelDescent
import Desingularization.SemistableReduction.GroundFieldChange.SubfieldDescent.SubfieldDescent

open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def CharZeroGroundValuationImplication : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints g.vE

theorem conclusion_of_five_conditions (hO : CharZeroGroundValuationImplication.{u}) (hL : CoherentAtEveryLevel.{u}) (hs : ExistsFormModelOfDefinedOverForm.{u}) (h1 : IdealDescends.{u}) (h2 : BlowupCommutesWithDescent.{u}) :
    BlowupCommutesWithDescentToSubfield.{u} := by
  intro kk _ _ _ g _ hR B K _ _ M X 𝔱 _ hX hI hC hV hXl hIl hVl
  have hbO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints g.Eb (hO kk g hR)
  have hbL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints M.E (hL kk g B M.toDiscreteSubfieldOver)
  obtain ⟨s⟩ := hs kk g B K X M hX hXl
  obtain ⟨s'⟩ := hs kk g B K (normalizedBlowup X 𝔱) M hV hVl
  have hX' : IsSeparatedVariety (M.formSpace X) := formModel_model_eq_formSpace s ▸ s.var
  have hV' : IsSeparatedVariety (M.formSpace (normalizedBlowup X 𝔱)) := formModel_model_eq_formSpace s' ▸ s'.var
  obtain ⟨𝔰, N, hi, hp, hg⟩ := h1 kk g B K M X 𝔱 hbO hbL hX hI hC hXl hIl
  have he := h2 kk g B K M X 𝔱 𝔰 hbO hbL hX hX' hV hXl hIl hVl hg
  exact ⟨𝔰, N, hX', hi, hp, he ▸ hV', he⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
