import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def ExistsLevelFormExtension : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (L' : DiscreteSubfield g), L.E ≤ L'.E →
    ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L''

end Desingularization.SemistableReduction.LevelIdeals
