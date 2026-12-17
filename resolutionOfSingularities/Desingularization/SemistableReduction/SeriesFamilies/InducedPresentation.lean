import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.InducedCommutation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem inducedPresentationProperties : ResidueMapInducedPresentationProperties k where
  ex ξ ρ p := ResidueMapInducedPresentationProperties.exists_induces_of_isResidueMap ξ ρ p
  grp ξ ρ p p' := ResidueMapInducedPresentationProperties.isGroupLaw_of_induces ξ ρ p p'
  rep ξ ρ p p' q q' R R' hs hR hR' hp hq :=
    ⟨ResidueMapInducedPresentationProperties.exists_isReparametrization_of_induces ξ ρ p q p' q' R R' hs hR hR' hp hq, ResidueMapInducedPresentationProperties.commutes_of_induces ξ ρ p q p' q' R R' hs hR hR' hp hq⟩
  res ξ ρ p p' A h := ResidueMapInducedPresentationProperties.induces_restrict_and_preservesCoeffs_residueImage ξ ρ p p' A h
  coef ξ ρ p p' S f := ResidueMapInducedPresentationProperties.hasCoeffsIn_residueImageSet_of_induces ξ ρ p p' S f
  tor ξ ρ _ G G' p p' hpc := ResidueMapInducedPresentationProperties.isTorusPresentation_of_induces ξ ρ G G' p p' hpc

end Desingularization.SemistableReduction.BallFamilies
