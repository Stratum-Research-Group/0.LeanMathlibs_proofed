import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def HasGenericFiberLogCoordinatesOverForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A R : Subalgebra g.vE.integer K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A → ¬ IsVertical g R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R → ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)), C.m = 0

end Desingularization.SemistableReduction.LevelIdeals
