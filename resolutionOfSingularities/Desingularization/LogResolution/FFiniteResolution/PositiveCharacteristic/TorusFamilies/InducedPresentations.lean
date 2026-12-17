import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CommutingPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem inducedPresentationProperties : InducedPresentationProperties k where
  ex ξ ρ p := InducedPresentationProperties.exists_inducesPresentation_of_isResidueMap ξ ρ p
  grp ξ ρ p p' := InducedPresentationProperties.isGroupLaw_of_inducesPresentation ξ ρ p p'
  rep ξ ρ p p' q q' R R' hs hR hR' hp hq :=
    ⟨InducedPresentationProperties.exists_isReparametrization_of_inducesPresentation ξ ρ p q p' q' R R' hs hR hR' hp hq,
      InducedPresentationProperties.presentationsCommute_of_inducesPresentation ξ ρ p q p' q' R R' hs hR hR' hp hq⟩
  res ξ ρ p p' A h := InducedPresentationProperties.inducesPresentation_comp_inclusion_and_preserves ξ ρ p p' A h
  coef ξ ρ p p' S f := InducedPresentationProperties.hasCoeffsIn_residueImageSet_of_inducesPresentation ξ ρ p p' S f
  tor ξ ρ _ G G' p p' hpc := InducedPresentationProperties.isTorusPresentation_of_inducesPresentation ξ ρ G G' p p' hpc

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
