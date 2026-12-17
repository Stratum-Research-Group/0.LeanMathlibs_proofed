import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CompactValuationSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem tubeTopology (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) (hsep : TubePointsSeparated vk) : TubeTopology vk where
  cont := fun hM hJ => continuousOn_idealNorm_of_isAdmissibleBlowup hv hi hp hm hsep hM hJ
  cont_open := fun hM hVW hJ => continuousOn_idealNorm_of_isOpenSubspace hv hi hp hm hsep hM hVW hJ
  cont_fun := fun hM hA hAW hf => continuousOn_eval_of_mem_chart hv hi hp hm hsep hM hA hAW hf
  compact := fun hM hVW => isCompact_normalizedTube_inter_tube hv hi hp hm hM hVW
  lcompact := valuationSpaceCompact hv hi hp hm hsep

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
