import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def StratumDescendsOfVertical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K),
    IsFunctionField g K → IsVertical g R → IsPointDefinedOverForm L R → HasLogCoordOfLevel L R → (∀ L' : FunctionFieldForm g K, L ≤ L' → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L'.restrictSubalgebra R)) → StratumDescends L R

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
