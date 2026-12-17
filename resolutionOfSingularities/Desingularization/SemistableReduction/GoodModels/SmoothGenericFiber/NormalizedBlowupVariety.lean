import Desingularization.SemistableReduction.GoodModels.GoodModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupDomination

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem isVariety_normalizedBlowup : NormalizedBlowupIsVariety.{u} := by
  intro kk _ _ _ g _ K _ _ L X J _ hV _ _ s'
  refine ⟨?_, eq_of_mem_normalizedBlowup_of_dominates hV J⟩
  obtain ⟨s, hfin, hch, hcov⟩ := s'.cov
  refine ⟨s, hfin, ?_, fun A hA => (hch A hA).1, hcov⟩
  obtain ⟨⟨sA, -, ⟨A', hA'⟩, -, hE⟩, -⟩ := s'.var
  have hS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' ⊥ ∈ s'.𝒳 := by
    rw [hE]; exact Set.mem_iUnion₂.2 ⟨A', hA', ⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨R, hR, -⟩ := s'.loc _ hS
  rw [hcov] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hA⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
