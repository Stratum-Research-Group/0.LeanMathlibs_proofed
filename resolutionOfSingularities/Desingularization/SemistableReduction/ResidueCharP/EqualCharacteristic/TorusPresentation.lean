import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.Torus
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem torusPresentationProperties_of_existsFieldOfDefinition (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hG : CommutativeAlgebra.GradedSubalgebraProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hA : CoeffSpanProperties vk)
    (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk) : TorusPresentationProperties vk where
  ex G hK := ⟨_, TorusPresentationProperties.isTorusPresentation_torusPresentation G hL hK⟩
  grp hp := TorusPresentationProperties.hasGroupLaw_of_isTorusPresentation hA hp
  scales hp f hf := TorusPresentationProperties.scalesByUnit_of_isHomogeneous hp f hf
  keeps hp hA' hAR := TorusPresentationProperties.mapsCoeffsInto_of_isLocalizationOf hG hA hp hA' hAR
  keeps_sp hp hV := TorusPresentationProperties.mapsCoeffsInto_of_isCoveredByHomogeneousCharts hB hG hA hp hV
  hom_of_keeps hp hA' hIA hI' hK := TorusPresentationProperties.eq_span_isHomogeneous_of_mapsCoeffsInto hG hp hA' hIA hI' hK
  invIdl_iff hp hV hJ := TorusPresentationProperties.isHomogeneousIdeal_iff_forall_mapsCoeffsInto hB hG hI hA hp hV hJ
  congr hp hp' := TorusPresentationProperties.eq_of_isTorusPresentation hp hp'

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
