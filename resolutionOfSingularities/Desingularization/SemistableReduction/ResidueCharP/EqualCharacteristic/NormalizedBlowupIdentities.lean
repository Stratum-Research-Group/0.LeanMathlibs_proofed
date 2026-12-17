import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupUniversalProperty
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealModification
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealPrincipal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupIdealOperations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupCenter
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem normalizedBlowupIdentities_of_realPointProperties {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hP : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K where
  eq_of := fun hW hIi hJi h1 h2 => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.normalizedBlowup_idealMul hB hV hI hN hW hIi hJi, by rw [idealMul_comm]⟩
  icl := fun hW hIi hJi h => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.normalizedBlowup_eq_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.normalizedBlowup_idealPow hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_trans h1 h2
  icl_test := fun hW hM hL hR => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal.mem_integralClosureIdeal_iff_of_isModification hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  isVariety := normalizedBlowupIsVariety_of_realPointProperties hB hV hI hN hP

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
