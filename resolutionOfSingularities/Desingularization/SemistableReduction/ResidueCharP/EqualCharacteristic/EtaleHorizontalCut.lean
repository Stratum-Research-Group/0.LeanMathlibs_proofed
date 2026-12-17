import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalPoints
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def EventuallyEtaleHorizontalCutAtLevel {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), A.c.M = [] → ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ → 0 < c →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ R ∈ L.formSpace A.variety, R ≤ L.restrictSubalgebra ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R L.uniformizerForm →
      ∃ (A' : Subalgebra L.valuation.integer L.FormField) (c' d : ℕ) (y : Fin c' → L.FormField) (W : Fin d → L.FormField) (b : Fin c ↪ Fin c'),
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0) ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ L.formSpace A.variety ∧
        Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range (fun l => y (b l)))

end Desingularization.SemistableReduction.LevelIdeals
