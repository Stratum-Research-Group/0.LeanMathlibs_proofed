import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ConormalMinorCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

theorem minorProductIsStable_of_discretelyValuedBaseSubfield {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : MinorProductIsStable vk := by
  intro K K' _ _ _ _ ξ ρ c y I S p p' _ _ hmin _ hind hS hN hII
  obtain ⟨h, -, -, hco⟩ := hind
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := p'
  dsimp only at h hco hS ⊢
  subst h
  have key : ∀ d : Fin p.N →₀ ℕ, Finsupp.equivMapDomain (finCongr rfl) d = d := fun d => by
    ext; simp
  have hξ : ∀ (f : ξ) d, coeff d (p.τ f) ∈ ξ := fun f d => by
    have := (hco f d).1; rwa [key] at this
  have hρ : ∀ (f : ξ) d, coeff d (τ' (ρ f)) = ρ ⟨_, hξ f d⟩ := fun f d => by
    obtain ⟨hf, e⟩ := hco f d
    rw [e]
    exact congrArg ρ (Subtype.ext (by simp only [key]))
  exact MinorProductIsStable.hasCoeffsIn_mulInvSpan_conormalMinors ρ p.τ τ' p.id0 id0' hξ hρ hmin.1 hS hN hII

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
