import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.CosupportedPowers
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.TrivialFrames
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.HorizontalLogCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CoherentLevelIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def VarietyAndIdealDescendToLargeLevels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K),
      Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → (∀ R ∈ X, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X I (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) → ∀ L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K,
      ∃ L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₁ ≤ L₂ ∧ ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₂ ≤ L → (∃ s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X, s.IsLogRegularOffSpecialFiber) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X I

theorem varietyAndIdealDescend_of_frameSpreadsOut (hEventuallyFrameSpreadsOut : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u}) (hDn : Desingularization.SemistableReduction.LevelSubrings.EventuallyExistsIdealForm.{u}) (hLO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealLevelOnOfLevelForm.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VarietyAndIdealDescendToLargeLevels.{u} := by
  intro p _ kk _ _ _ g _ K _ _ X I hF hV hh hI hIc L₁
  obtain ⟨F, rfl, hπ, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsTrivialFrameOfVariety p kk g K X hF hV hh
  obtain ⟨La, ha⟩ := hEventuallyFrameSpreadsOut kk g K 0 F (fun R _ => by rw [hπ]) ⟨L₁⟩
  obtain ⟨Lb, hb⟩ := hDn kk g K F.X I hV hI hIc ⟨L₁⟩
  obtain ⟨Lc, hac, hbc⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 La Lb
  obtain ⟨L₂, hc2, h12⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 Lc L₁
  refine ⟨L₂, h12, fun L hL => ?_⟩
  obtain ⟨s, -, hs, -⟩ := ha L (le_trans hac (le_trans hc2 hL))
  obtain ⟨𝔍, h𝔍, -, hdn⟩ := hb L (le_trans hbc (le_trans hc2 hL)) s
  exact ⟨⟨s, hs⟩, hLO kk g K L F.X s I 𝔍 hV hI h𝔍 hdn⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
