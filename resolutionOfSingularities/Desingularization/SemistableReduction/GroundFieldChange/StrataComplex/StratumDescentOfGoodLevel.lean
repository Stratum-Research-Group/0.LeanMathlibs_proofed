import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def StratumDescendsOfGoodLevel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb]
    (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K),
    IsFunctionField g K → IsVertical g R → IsPointDefinedOverForm L R → HasLogCoordOfLevel L R → (∀ L' : FunctionFieldForm g K, L ≤ L' → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L'.restrictSubalgebra R)) → StratumDescends L R

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
