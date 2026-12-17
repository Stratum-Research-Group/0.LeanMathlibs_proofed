import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedPresentationCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem inducedPresentationProperties_of_residueMapPreservesLargeField (hRLev : ResidueMapPreservesLargeFieldOfDefinition vk) : InducedPresentationProperties vk where
  ex ξ ρ p := InducedPresentationProperties.exists_inducesPresentation hRLev ξ ρ p
  grp ξ ρ p p' := InducedPresentationProperties.hasGroupLaw_of_inducesPresentation ξ ρ p p'
  rep ξ ρ p p' q q' R R' hs _ _ hpt hR hR' hp hq :=
    ⟨InducedPresentationProperties.exists_isChangeOfParameters_of_inducesPresentation hRLev ξ ρ p q p' q' R R' hs hpt hR hR' hp hq,
      InducedPresentationProperties.commuteUpToSubstitution_of_inducesPresentation hRLev ξ ρ p q p' q' R R' hs hpt hR hR' hp hq⟩
  res ξ ρ p p' A h := InducedPresentationProperties.inducesPresentation_inclusion_and_mapsCoeffsInto ξ ρ p p' A h
  coef ξ ρ p p' S f := InducedPresentationProperties.hasCoeffsIn_residueImageSet_of_inducesPresentation ξ ρ p p' S f
  tor ξ ρ _ G G' p p' hpc := InducedPresentationProperties.isTorusPresentation_of_inducesPresentation ξ ρ G G' p p' hpc

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
