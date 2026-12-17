import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem modelProperties_of_axioms (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hII : IntegralClosureIdealInvariant vk) (hVT : ValuativeTest vk)
    (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hPt : ValuationPointProperties vk) (hCG : ExtendByClosureProperties vk) (hBC : NormalizedBlowupCompEq vk) : ModelProperties vk where
  var := fun hW => by obtain ⟨J, hJ, rfl⟩ := hW; exact normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ
  self := fun F => isAdmissibleBlowup_self_and_boundaryIdeal hI hN2 F
  isModel_normalizedBlowup := fun hW hJ => isAdmissibleBlowup_normalizedBlowup (blowupOfBlowupIsBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_hasCenter_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_seminormPoint_hasCenter_of_mem hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_mem_tube hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_common_isModification hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIsAdmissibleIdeal hB hV hI hN hN2
  piPow := boundaryIdealPowLE hI
  closeUp := closureExtendsIdeal hB hV hI hN hN2 hCG
  normalizedBlowupNormalizedBlowup := blowupOfBlowupIsBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
