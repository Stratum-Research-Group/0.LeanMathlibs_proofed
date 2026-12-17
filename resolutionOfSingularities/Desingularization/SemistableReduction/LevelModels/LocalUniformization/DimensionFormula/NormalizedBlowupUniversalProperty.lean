import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BlowupOfVariety
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem normalizedBlowupUniversalProperty (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hC : IntegralClosureOfIdealProperties vk) (hN : NormalizedBlowupProperties vk) (hP : ValuationPointProperties vk) :
    NormalizedBlowupUniversalProperty vk where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_idealMul hB hV hI hN hW hIi hJi, by rw [idealMul_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_idealPow hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_trans h1 h2
  icl_test := fun hW hM hL hR => mem_integralClosureIdeal_iff_of_isModification hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  normalizedBlowupVariety := blowupOfVarietyIsVariety hB hV hI hN hP

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
