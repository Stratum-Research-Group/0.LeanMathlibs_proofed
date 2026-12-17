import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupComposition
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties
universe u
variable (k : Type u) [CommRing k]

theorem blowupModelProperties_of_specAxioms (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hIc : IntegralClosureAxioms k) (hII : IntegralClosureIdealIsHomogeneous k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : LocalSeminormProperties k) (hCG : ExtendByClosureIsCoherent k) (hBC : NormalizedBlowupOfNormalizedBlowup k) : BlowupModelProperties k where
  var := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  self := fun F => isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal hI hN2 F
  isBlowupModel_normalizedBlowup := fun hW hJ => isBlowupModel_normalizedBlowup_of_normalizedBlowupComp (normalizedBlowupComp_of_normalizedBlowupOfNormalizedBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_isCentredAt_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_isCentredAt_of_mem_isBlowupModel hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_mem_tube_of_isBlowupModel hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_isBlowupModel_common_isModification hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackToOpenIsAdmissibleIdeal_of_specAxioms hB hV hI hN hN2
  piPow := boundaryIdealPowLeAdmissibleIdeal_of_idealSheafAxioms hI
  closeUp := extendByClosureAdmissible_of_isCoherent hB hV hI hN hN2 hCG
  normalizedBlowup_normalizedBlowup := normalizedBlowupComp_of_normalizedBlowupOfNormalizedBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
