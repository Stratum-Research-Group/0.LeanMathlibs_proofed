import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GoodModelsOfTrivialFrame
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def SemistableOfHorizontalLogCoordinates : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField),
    Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
