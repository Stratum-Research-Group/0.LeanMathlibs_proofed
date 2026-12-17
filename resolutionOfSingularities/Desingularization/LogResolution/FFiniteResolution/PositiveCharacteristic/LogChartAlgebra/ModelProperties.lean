import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ModelBlowupComposition
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
universe u
variable (k : Type u) [Field k]

theorem modelProperties_of_normalizedBlowupProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosurePreservesInvariance k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) : ModelProperties k where
  var := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  self := fun F => isNormalizedBlowup_space_and_isAdmissibleIdeal hI hN2 F
  isModel_normalizedBlowup := fun hW hJ => isNormalizedBlowup_normalizedBlowup (blowupCompExists_of_normalizedBlowupCompEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_hasCenter_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_seminormPoint_hasCenter_of_mem hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_mem_tube hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_common_isModification hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIsAdmissible_of_normalizedBlowupProperties hB hV hI hN hN2
  piPow := boundaryPowSubsetIdeal_of_idealSheafProperties hI
  closeUp := closeUpExtendsIdeal_of_closureExtensionOfIdeal hB hV hI hN hN2 hCG
  normalizedBlowupComp := blowupCompExists_of_normalizedBlowupCompEqBlowupMul hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
