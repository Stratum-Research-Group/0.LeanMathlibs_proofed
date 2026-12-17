import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TubeCenter
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdeals
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleBlowups
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem modelProperties_of_iteratedBlowupEqBlowup {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hII : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureGradingInvariant vk K) (hVT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ValuativeCriteria vk K)
    (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hPt : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K) (hCG : ExtendByClosureProperties vk) (hBC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedBlowupEqBlowup vk K) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ModelProperties vk K where
  var := fun hW => by
    obtain ⟨J, hJ, rfl⟩ := hW
    exact normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  self := fun F => isAdmissibleBlowup_self_and_isAdmissibleIdeal_boundary hI hN2 F
  isModel_blowup := fun hW hJ => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup.isAdmissibleBlowup_normalizedBlowup (blowupOfBlowupIsBlowup_of_iteratedBlowupEqBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ
  centre := fun hW hw => existsUnique_mem_hasCenter_of_mem_tube hB hV hI hN hN2 hPt hW hw
  surj := fun hW hR => exists_mem_tube_hasCenter_of_mem hB hV hI hN hN2 hPt hVT hW hR
  pos := fun hW hVW hJ hc hw => idealNorm_pos_of_isCosupportedIn_boundary hB hV hI hN hN2 hPt hW hVW hJ hc hw
  qops := fun _ hVW hI' hJ' => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup.isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII ⟨subset_rfl, hVW.2⟩ hI' hJ'
  join := fun hW hW' => exists_common_isAdmissibleBlowup hB hV hI hIc hII hN hN2 hW hW'
  pullbackIdealQuasiCoherent := pullbackIdealQuasiCoherent_of_normalizedBlowupIdentities hB hV hI hN hN2
  piPow := powUniformizerLeIdeal_of_idealSheafProperties hI
  closeUp := idealExtendsByClosure_of_extendByClosureProperties hB hV hI hN hN2 hCG
  iterated_blowup := blowupOfBlowupIsBlowup_of_iteratedBlowupEqBlowup hB hV hI hIc hII hN hN2 hPt hCG hBC

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
