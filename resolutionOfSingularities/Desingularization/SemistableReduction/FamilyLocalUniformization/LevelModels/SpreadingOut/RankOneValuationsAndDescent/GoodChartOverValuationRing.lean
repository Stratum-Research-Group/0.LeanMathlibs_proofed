import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def GoodChartOverValuationRing : Prop := ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE

def HorizontalChartsCoverHorizontalPoints : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (j : ℕ)
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE → (∀ R ∈ F.X, F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R) →
    ∃ (n : ℕ) (B : Fin n → Subalgebra g.vE.integer K) (c d : Fin n → ℕ) (y : ∀ k, Fin (c k) → K) (W : ∀ k, Fin (d k) → K),
      (∀ k, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (B k) (c k) (d k) (y k) (W k)) ∧ ∀ R ∈ F.X, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ k, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (B k)

def EventuallyGoodOnHorizontalChart : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart B c d y W →
    ∀ L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∃ L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₁ ≤ L → ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
