import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def ExistsEtaleLevelChartAtHorizontalPoint : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A → (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → ∃ A' : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ IsGenericFiberChartAt L (L.restrictSubalgebra A')

def EventuallyExistsGradedSpread : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (j : ℕ)
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j), (∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R) → Nonempty (FunctionFieldForm g K) →
    EventuallyLarge fun L : FunctionFieldForm g K => ∃ (s : FormModel L F.X) (G' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading L.valuation L.FormField j),
      G'.IsCoveredByHomogeneousCharts s.𝒳 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 L.groundConstantIdeal ∧ G'.IsHomogeneousIdeal s.𝒳 L.groundConstantIdeal ∧
      (∀ l x, x ∈ G'.pc l ↔ L.incl x ∈ F.G.pc l) ∧
      ∀ S ∈ s.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → IsLogChartPoint L s.𝒳 S

end Desingularization.SemistableReduction.LevelIdeals
