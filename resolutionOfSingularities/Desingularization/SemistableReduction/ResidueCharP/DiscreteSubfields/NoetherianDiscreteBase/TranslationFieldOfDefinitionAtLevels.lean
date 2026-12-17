import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FieldOfDefinitionExistence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranslationPreservesFieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem translationMapsFieldOfDefinitionToPowerSeries_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk := by
  intro K _ _ σ _ x ε τ₀ hm ht hs hK
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mapsFieldOfDefinitionToPowerSeries_of_isTranslationBy vk x ε τ₀ hm ht hs ⊤ (hD.isFieldOfDefinition_top_of_essFiniteType hK)

theorem translationMapsFieldOfDefinitionToPowerSeries_atAllLevels : IsTrueOnDiscreteSubfieldsOverCharZero.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk :=
  fun _ _ _ _ _ L => translationMapsFieldOfDefinitionToPowerSeries_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
