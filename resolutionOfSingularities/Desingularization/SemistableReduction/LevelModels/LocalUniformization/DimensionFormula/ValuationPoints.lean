import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointRpow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem valuationPointProperties_of_integralClosureOfIdealProperties (hIcl : IntegralClosureOfIdealProperties vk) : ValuationPointProperties vk where
  loc w := ValuationPointProperties.isLocalSubalgebra_support w
  cen_loc c := ValuationPointProperties.isLocalSubalgebra_of_hasCenter c
  cen_ex hA h1 := ValuationPointProperties.exists_mem_spec_hasCenter hA h1
  cen_val w := ValuationPointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuationPointProperties.eq_of_hasCenter_of_hasCenter hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuationPointProperties.exists_eq_idealNorm_and_le_of_span_eq hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := ValuationPointProperties.idealNorm_idealMul_idealAdd_idealPow hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuationPointProperties.idealNorm_pullback_of_isOver hW hW' hO hJ h
  norm_res hW hVW h := ValuationPointProperties.idealNorm_eq_of_subset hW hVW h
  pow w t htr ht := ValuationPointProperties.exists_isRpow_idealNorm_rpow w t htr ht
  ext h h' hv := ValuationPointProperties.eq_of_mem_spec_of_toFun_eq h h' hv

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
