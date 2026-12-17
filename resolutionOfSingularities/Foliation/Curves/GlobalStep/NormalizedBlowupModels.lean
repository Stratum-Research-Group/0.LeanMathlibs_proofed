import Foliation.Curves.GlobalStep.ModelBlowupAndJoin

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Patching GlobalStep Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra
universe u
variable (k : Type u) [Field k]

theorem modelProperties_of_chartProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) : ModelProperties k where
  isVariety_and_modif_of_isModel := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ
  isModel_self := fun F => isModel_self_and_isAdmissibleIdeal_frameIdeal hI hN2 F
  isModel_normalizedBlowup := fun hW hJ => isModel_nbl_of_isAdmissibleIdeal (blowupOfBlowupIsBlowup_of_blowCore hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  existsUnique_center := fun hW hw => existsUnique_centre_of_isModel hB hV hI hN hN2 hPt hW hw
  exists_tube_point_center := fun hW hR => exists_tube_point_centred_of_isModel hB hV hI hN hN2 hPt hVT hW hR
  idealNorm_pos := fun hW hVW hJ hc hw => inorm_pos_of_isCosupportedIn_pull hB hV hI hN hN2 hPt hW hVW hJ hc hw
  isAdmissibleIdeal_idealOps := fun _ hVW hI' hJ' => isAdmissibleIdeal_closed_under_operations hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  exists_common_modif := fun hW hW' => exists_isModel_modif_both hB hV hI hIc hII hN hN2 hW hW'
  pullbackIsAdmissible := pullbackIsAdmissible_of_normalizedBlowupHypotheses hB hV hI hN hN2
  existsPowBoundaryIdealLe := existsPowBoundaryIdealLe_of_idls hI
  admissibleIdealExtendsByClosure := admissibleIdealExtendsByClosure_of_closeGen hB hV hI hN hN2 hCG
  blowupOfBlowupIsBlowup := blowupOfBlowupIsBlowup_of_blowCore hB hV hI hIc hII hN hN2 hPt hCG hBC

end Foliation.Curves.GlobalStep
