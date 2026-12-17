import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsEtaleCutAt {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K) (ξ R : Subalgebra vk.integer K) (c : ℕ) : Prop :=
  ∃ (A' : Subalgebra vk.integer K) (c' d : ℕ) (y : Fin c' → K) (W : Fin d → K) (b : Fin c ↪ Fin c'),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0) ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ Y ∧ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range (fun l => y (b l)))

end Desingularization.SemistableReduction.LevelIdeals
