import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousIdealPreservation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusPresentationProperties_of_powerSeriesMapProperties (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hA : PowerSeriesMapProperties k) : TorusPresentationProperties k where
  ex G := ⟨_, TorusPresentationProperties.isTorusPresentation_torusPresentation G⟩
  grp hp := TorusPresentationProperties.isGroupLaw_of_isTorusPresentation hA hp
  scales hp f hf := TorusPresentationProperties.isUnitMultiple_expansion_of_isHomogeneous hp f hf
  keeps hp hA' hAR := TorusPresentationProperties.preserves_localization_of_isTorusPresentation hG hA hp hA' hAR
  keeps_sp hp hV := TorusPresentationProperties.preserves_space_of_isTorusPresentation hB hG hA hp hV
  hom_of_keeps hp hA' hIA hI' hK := TorusPresentationProperties.eq_spanIn_isHomogeneous_of_preserves hG hp hA' hIA hI' hK
  invIdl_iff hp hV hJ := TorusPresentationProperties.isHomogeneousIdeal_iff_preserves hB hG hI hA hp hV hJ
  congr hp hp' := TorusPresentationProperties.eq_of_isTorusPresentation hp hp'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
