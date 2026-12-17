import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResiduePreimage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem le_of_mem_spec_over_integer {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    {A R : Subalgebra vk.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

end Desingularization.SemistableReduction.LevelIdeals
