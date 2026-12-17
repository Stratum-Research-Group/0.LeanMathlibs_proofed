import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SimplexMonoidOfSemistable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem semistableIffSimplexMonoid (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk)
    (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hExponentEqZeroOfIsUnitTerm : ExponentEqZeroOfIsUnitTerm vk) : SemistableIffSimplexMonoid vk := by
  intro K _ _ π R hR C
  haveI : IsLocalRing R := hB.loc_iff.1 (hB.pt hR).1
  constructor
  · rintro ⟨C', hC'⟩
    exact StandardSimplexMonoids.monoid_eq_standardSimplex_of_isSemistable hMonomialEqUnitMulTerm hTermMemMonomialsAndNonUnitIff hExponentEqZeroOfIsUnitTerm hR C C' hC'
  · rintro (h0 | ⟨f, χ, ϖ, h0, h1, hf⟩)
    · exact ⟨C, Or.inl h0⟩
    · exact StandardSimplexMonoids.exists_isSemistable_of_monoid_eq_standardSimplex C f χ ϖ h0 h1 hf

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
