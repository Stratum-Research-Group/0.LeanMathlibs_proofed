import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def LevelFormGood : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
