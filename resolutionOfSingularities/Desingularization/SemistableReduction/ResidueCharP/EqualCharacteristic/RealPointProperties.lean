import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuationPoints
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IdealNormBounds
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem realPointProperties_of_integralClosureProperties {K : Type u} [Field K] [Algebra k K] (hIcl : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K where
  loc w := ValuationPointProperties.isLocalSubalgebra_support w
  cen_loc c := ValuationPointProperties.isLocalSubalgebra_of_hasCenter c
  cen_ex hA h1 := ValuationPointProperties.exists_mem_spec_hasCenter hA h1
  cen_val w := ValuationPointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuationPointProperties.eq_of_hasCenter_of_hasCenter hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuationPointProperties.exists_eq_idealNorm_and_le_of_span_eq hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := IdealNormBounds.idealNorm_mul_add_pow_integralClosure_bounds hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuationPointProperties.idealNorm_pullback_of_isOver hW hW' hO hJ h
  norm_res hW hVW h := ValuationPointProperties.idealNorm_eq_of_subset hW hVW h
  pow w t htr ht := ValuationPointProperties.exists_isRpow_idealNorm_rpow w t htr ht
  ext h h' hv := ValuationPointProperties.eq_of_mem_spec_of_toFun_eq h h' hv

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
