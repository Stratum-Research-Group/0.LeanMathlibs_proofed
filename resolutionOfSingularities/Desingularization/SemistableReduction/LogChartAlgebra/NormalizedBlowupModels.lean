import Desingularization.SemistableReduction.LogChartAlgebra.ModelNormalizedBlowupComposition
namespace Desingularization.SemistableReduction.BirationalAlgebra

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties

universe u

variable (k : Type u) [Field k]

theorem normalizedBlowupModelProperties_of_normalizedBlowupComp (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) : NormalizedBlowupModelProperties k where
  var := fun hW => by
    obtain ⟨J, hJ, rfl⟩ := hW
    exact isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ
  self := fun F => isModel_self_and_isQuasiCoherent_pi hI hN2 F
  isModel_blowup := fun hW hJ => isModel_normalizedBlowup (blowupComposition_of_normalizedBlowupComp hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_mem_hasCenter_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_mem_tube_hasCenter_of_mem hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_isCosupportedIn hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isQuasiCoherent_mul_add_pow_integralClosure_radical hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_common_isProperBirational hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIsQuasiCoherent_of_normalizedBlowupProperties hB hV hI hN hN2
  piPow := existsPowIdealLe_of_coherentIdealProperties hI
  closeUp := closureExtendsIdeal_of_closureExtensionProperties hB hV hI hN hN2 hCG
  blowupOfBlowup := blowupComposition_of_normalizedBlowupComp hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.SemistableReduction.BirationalAlgebra
