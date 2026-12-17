import Mathlib
import Together.Embedded.ELeaves
import Together.Embedded.FinalParts.Defs
import Together.Embedded.FinalParts.CartierComap
import Together.Embedded.FinalParts.SncCartier
import Together.Embedded.EmbeddedResolution
import Together.Embedded.FinalParts.ThirdStage
import Together.Embedded.FinalParts.CartierOffZ
import Together.Embedded.FinalCall

universe u

namespace Together.Embedded

theorem embeddedAssemblyOfStages : EmbeddedAssemblyOfStages.{u} :=
  embeddedAssemblyOfStages_of_parts cartierComapOfBlowupRegular sncOfCartierInsideSnc

open Desingularization in
theorem secondStrictCallWithDivision_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    SecondStrictCallWithDivision.{u} :=
  secondStrictCallWithDivision_of_parts cartierComapOfBlowupRegular (thirdStageCallHypotheses_of hFT hG hFF)
    CartierOffZ.secondCallCartierOffZ

end Together.Embedded
