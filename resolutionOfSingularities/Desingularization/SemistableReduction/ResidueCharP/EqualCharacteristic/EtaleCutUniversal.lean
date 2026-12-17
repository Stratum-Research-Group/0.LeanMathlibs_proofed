import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCut
universe u

namespace Desingularization.SemistableReduction.LevelIdeals

theorem IsEtaleCutAt.univ {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} {ξ R : Subalgebra vk.integer K} {c : ℕ} (h : IsEtaleCutAt π Y ξ R c) :
    IsEtaleCutAt π Set.univ ξ R c := by
  obtain ⟨A', c', d, y, W, b, h1, h2, -, h4⟩ := h
  exact ⟨A', c', d, y, W, b, h1, h2, Set.subset_univ _, h4⟩

end Desingularization.SemistableReduction.LevelIdeals
