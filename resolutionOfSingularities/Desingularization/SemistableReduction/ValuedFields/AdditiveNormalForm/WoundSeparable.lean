import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem isSeparable {p : ℕ} [Fact p.Prime] (hBasicTower : basicTower.{u}) (hCharacterExtension : characterExtension.{u})
    (hSplitCharacter : splitCharacter.{u} p) (hPA : IsAnisotropicPolynomial.{u} p) : DimensionThree.IsSeparablyWound.{u} p := by
  intro κ κ' _ _ _ φ j e m u b J hu hu' hJ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isWound_map hBasicTower hCharacterExtension hSplitCharacter hPA φ b J hu hu' hJ
  · exact isWound_of_map φ J
  · intro g hg
    exact isWound_conj_iff J g hg

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
