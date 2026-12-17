import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.InvariantIdealCoeffs
namespace Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem hasTorusPresentations (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : BirationalAlgebra.GradingProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hA : CoeffSpanProperties k) : HasTorusPresentations k where
  ex G := ⟨_, HasTorusPresentations.isTorusPresentation_torusPresentation G⟩
  grp hp := HasTorusPresentations.isGroupLaw_of_isTorusPresentation hA hp
  scales hp f hf := HasTorusPresentations.mapsToUnitMultiple_of_isHomogeneous hp f hf
  keeps hp hA' hAR := HasTorusPresentations.preservesCoeffs_of_isLocalizationOf hG hA hp hA' hAR
  keeps_sp hp hV := HasTorusPresentations.preservesCoeffs_of_isCoveredByInvariantCharts hB hG hA hp hV
  hom_of_keeps hp hA' hIA hI' hK := HasTorusPresentations.eq_spanIn_isHomogeneous_of_preservesCoeffs hG hp hA' hIA hI' hK
  invIdl_iff hp hV hJ := HasTorusPresentations.invariantIdeal_iff_forall_preservesCoeffs hB hG hI hA hp hV hJ
  congr hp hp' := HasTorusPresentations.eq_of_isTorusPresentation hp hp'

end Desingularization.SemistableReduction.BallFamilies
