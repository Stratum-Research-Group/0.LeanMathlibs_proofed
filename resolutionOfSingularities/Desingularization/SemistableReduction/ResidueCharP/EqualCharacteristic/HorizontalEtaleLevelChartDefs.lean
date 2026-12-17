import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalPoints
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldFoundations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def SmoothGenericFiberOfGoodHorizontal : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (A : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
    Algebra.Smooth g.Eb (Algebra.adjoin g.Eb (A : Set K))

def SmoothGenericFiberDescendsToLevel : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A → Algebra.Smooth g.Eb (Algebra.adjoin g.Eb (A : Set K)) →
    Algebra.Smooth L.E (Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField))

def EtaleLevelChartOfSmooth : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A → Algebra.Smooth L.E (Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → ∃ A' : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧
      R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ IsGenericFiberChartAt L (L.restrictSubalgebra A')

theorem existsEtaleLevelChartAtHorizontalPoint_of_smooth (h₁ : SmoothGenericFiberOfGoodHorizontal.{u}) (h₂ : SmoothGenericFiberDescendsToLevel.{u}) (h₃ : EtaleLevelChartOfSmooth.{u}) : ExistsEtaleLevelChartAtHorizontalPoint.{u} := by
  intro kk _ g K _ _ L A hF hA hL hG R hR hV
  exact h₃ kk g K L A hF hA hL (h₂ kk g K L A hF hA hL (h₁ kk g K A hF hA hG)) R hR hV

end Desingularization.SemistableReduction.LevelIdeals
