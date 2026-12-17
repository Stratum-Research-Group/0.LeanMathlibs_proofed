import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeTorusPerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPreservesPointsAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubeTorusCompat : CubeTorusCompat vk :=
  CubeTorusCompat.cubeTorusCompat_of_perfectBaseField k

theorem ballPreservesPoints_of_ballPresentationProperties (hF : BallPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hS : CoeffSpanProperties vk) (hV : ValuativeTest vk) (hP : ValuationPointProperties vk) (hVar : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) : BallPreservesPoints vk :=
  CubeTorusCompat.ballPreservesPoints_of_ballPresentation_of_coeffPreservation k hF hK hS hV hP hVar hI hB hN

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
