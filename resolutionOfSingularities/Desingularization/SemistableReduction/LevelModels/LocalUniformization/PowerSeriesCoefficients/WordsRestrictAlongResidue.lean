import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ExpansionReindexing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wordsRestrictAlongResidue : WordsRestrictAlongResidue vk := by
  intro A K' _ _ F' c' ξ ρ φ hR z' hz' z hB l hl
  obtain ⟨l₀, rfl, hl₀⟩ := hl
  obtain ⟨l₀', h3, h4⟩ := ExpansionReindexing.exists_forall₂_of_forall₂
    (R3 := fun (m' : PresentationFamily F'.X) p' => p' ∈ m'.presentationsAt z') (R4 := InducesPresentation ξ ρ)
    (fun m m' p h1 h2 => (h1 z' hz' z hB).2 p h2) hR.lifts hl₀
  obtain ⟨e, he⟩ := ExpansionReindexing.exists_equiv_coeff_expansionOfList_of_forall₂ ξ ρ (List.Forall₂.cons hR.tor h4)
  exact ⟨c'.tor :: l₀', ⟨l₀', rfl, h3⟩, e, he⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
