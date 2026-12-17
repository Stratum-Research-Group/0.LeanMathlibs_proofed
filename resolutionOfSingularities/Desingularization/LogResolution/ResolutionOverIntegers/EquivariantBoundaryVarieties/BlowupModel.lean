import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties
universe u
variable (k : Type u) [CommRing k]

theorem modelProperties_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hPt : ValuativePointProperties k) (hCG : ExtensionByClosure k) (hBC : BlowupBlowupEqBlowupMul k) : ModelProperties k where
  var := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact isNormalVariety_normalizedBlowup_isModification hB hV hI hN hN2 hJ
  self := fun F => isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal hI hN2 F
  isModel_blowup := fun hW hJ => isBlowupModel_normalizedBlowup (iteratedBlowupIsBlowup_of_blowupBlowupEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_isCentredAt_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_mem_tube_isCentredAt hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_mem_tube hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_isBlowupModel_isModification_of_both hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIsQIdeal_of_normalizedBlowupCalculus hB hV hI hN hN2
  piPow := boundaryPowSubset_of_idealSheafProperties hI
  closeUp := isAdmissibleIdeal_extendByClosure_of_extensionByClosure hB hV hI hN hN2 hCG
  blowupBlowup := iteratedBlowupIsBlowup_of_blowupBlowupEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
