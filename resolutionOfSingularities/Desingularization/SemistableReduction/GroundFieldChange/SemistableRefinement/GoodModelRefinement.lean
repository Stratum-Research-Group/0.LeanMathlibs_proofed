import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def SemistableRefinementFamilyExists : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g

def SemistableReductionOfGoodModelOfRefinement : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsGoodNormalizedBlowup g → ExistsSemistableMonomialRefinement g → ExistsSemistableBlowupForm g

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
