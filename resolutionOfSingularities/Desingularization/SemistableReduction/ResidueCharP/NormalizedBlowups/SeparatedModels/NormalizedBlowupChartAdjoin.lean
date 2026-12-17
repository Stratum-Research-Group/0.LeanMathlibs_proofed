import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureConsequences
namespace Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem exists_normalizedBlowupChart_eq_adjoin_integralClosure {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K)
    (A : Subalgebra vk.integer K) (S : Set K) (hA : IsAffineChart A) (hS : S.Finite) (hSA : S ⊆ A) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin vk.integer ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) :=
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.eventuallyBlowupChartEqAdjoinIntegralClosurePow_of_integralClosureProperties hK A S hA hS hSA

end Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
