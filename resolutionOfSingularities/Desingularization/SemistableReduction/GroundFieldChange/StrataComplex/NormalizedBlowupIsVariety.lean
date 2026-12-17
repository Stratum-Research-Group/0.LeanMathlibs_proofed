import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupDomination
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StrataConeComplexRefinement

namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u

theorem isVariety_normalizedBlowup {kk : Type u} [Field kk] [IsAlgClosed kk] [CharZero kk] {g : RankOneBase kk} {K : Type u} [Field K]
    [Algebra g.Eb K] {L : FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    (s' : FormModel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J) := by
  refine ⟨?_, eq_of_mem_normalizedBlowup_of_dominates hV J⟩
  obtain ⟨s, hfin, hch, hcov⟩ := s'.cov
  refine ⟨s, hfin, ?_, fun A hA => (hch A hA).1, hcov⟩
  obtain ⟨⟨sA, -, ⟨A', hA'⟩, -, hE⟩, -⟩ := s'.var
  have hS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' ⊥ ∈ s'.𝒳 := by
    rw [hE]
    exact Set.mem_iUnion₂.2 ⟨A', hA', ⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨R, hR, -⟩ := s'.loc _ hS
  rw [hcov] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hA⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
