import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureConsequences
namespace Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem exists_pow_span_mul_normalization_mem {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (hK : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K)
    (O : Subalgebra vk.integer K) (c : Set K) (hFG : O.FG) (hFr : IsFractionSubalgebra O)
    (hc : c.Finite) (hcO : c ⊆ O) (hyp : ∀ R ∈ spec O, (∃ g ∈ c, IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∀ h ∈ normalization O, x * h ∈ O :=
  Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.conductorContainsPowOfNormalLocus_of_integralClosureProperties hK O c hFG hFr hc hcO hyp

end Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
